using System;
using System.Collections.Generic;
using System.Linq;

// Una interfaz es una matriz binaria entre dos copias etiquetadas de Petersen.
// Sólo se suprimen permutaciones de las cinco letras del segundo Petersen.
public static class InterfacesPetersen {
    static int[] adj, pop, order, row, used, halves, triples;
    static int[][] images;
    static long complete, visited, failed;
    static int[] five,internalE;static int maxTrade4,maxTrade2,maxTrade1,maxTrade16,maxTieEnergy;
    static int ratioN,ratioD,hardRowSum;
    static int worst,tight,badRows,badMatching,worstMean,worstRowMean,worstFreeMean;
    static int[] witness,witnessRow,witnessMean,witnessRowMean;
    static int Assignment(int[,] c,int n){
        // Algoritmo húngaro entero de potenciales, para una ley con marginales uniformes.
        int[] u=new int[n+1],v=new int[n+1],p=new int[n+1],way=new int[n+1];
        for(int i=1;i<=n;i++){
            p[0]=i;int j0=0;int[] min=new int[n+1];bool[] seen=new bool[n+1];
            for(int k=0;k<=n;k++)min[k]=100000;
            do {
                seen[j0]=true;int i0=p[j0],delta=100000,j1=0;
                for(int j=1;j<=n;j++)if(!seen[j]){
                    int cur=c[i0-1,j-1]-u[i0]-v[j];
                    if(cur<min[j]){min[j]=cur;way[j]=j0;}
                    if(min[j]<delta){delta=min[j];j1=j;}
                }
                for(int j=0;j<=n;j++)if(seen[j]){u[p[j]]+=delta;v[j]-=delta;}else min[j]-=delta;
                j0=j1;
            }while(p[j0]!=0);
            do{int j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0!=0);
        }
        if(p.Skip(1).Distinct().Count()!=n || p.Skip(1).Any(vv=>vv<1 || vv>n))throw new Exception("Asignación incompleta");
        int cost=0;for(int j=1;j<=n;j++)cost+=c[p[j]-1,j-1];
        if(cost!=-v[0])throw new Exception("Fallo de asignación");
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(u[i+1]+v[j+1]>c[i,j])throw new Exception("Fallo dual");
        return cost;
    }
    static bool augment(int i,int[,] c,int[] col,bool[] seen) {
        for(int j=0;j<60;j++)if(!seen[j] && c[i,j]<=4){seen[j]=true;
            if(col[j]<0 || augment(col[j],c,col,seen)){col[j]=i;return true;}}
        return false;
    }
    static void Search(int depth, int[] stab) {
        visited++;
        if(depth==10) {
            complete++;
            int lo=15, prescribed=0,rowTotal=0,freeTotal=0,total4=0,total2=0,total1=0,total16=0,totaltie=0;int[,] table=new int[60,60];
            for(int idx=0;idx<60;idx++){
                int one=0,two=0,three=0;
                for(int i=0;i<10;i++)if((halves[idx]&(1<<i))!=0){
                    three|=(two&row[i]);two|=(one&row[i]);one|=row[i];
                }
                // La suma de los cinco precios menores se obtiene por capas.
                freeTotal+=Math.Max(0,pop[one]-5)+Math.Max(0,pop[two]-5)+Math.Max(0,pop[three]-5);
                int v4=100,v2=100,v1=100,v16=1000;
                foreach(int t in five){int cost=pop[t&one]+pop[t&two]+pop[t&three],e=internalE[t];
                    v16=Math.Min(v16,16*cost+e);v4=Math.Min(v4,4*cost+e);v2=Math.Min(v2,2*cost+e);v1=Math.Min(v1,cost+e);}
                total16+=v16;totaltie+=v16%16;total4+=v4;total2+=v2;total1+=v1;
                int min=15;
                for(int j=0;j<60;j++){int t=halves[j], cost=pop[one&t]+pop[two&t]+pop[three&t];
                    table[idx,j]=cost;min=Math.Min(cost,min);}
                rowTotal+=min;lo=Math.Min(lo,min);prescribed=Math.Max(prescribed,min);
            }
            if(totaltie>120 && (240-freeTotal)*ratioD < ratioN*(totaltie-120)){ratioN=240-freeTotal;ratioD=totaltie-120;}
            if(freeTotal==240)maxTieEnergy=Math.Max(maxTieEnergy,totaltie);maxTrade16=Math.Max(maxTrade16,total16);maxTrade4=Math.Max(maxTrade4,total4);maxTrade2=Math.Max(maxTrade2,total2);maxTrade1=Math.Max(maxTrade1,total1);
            worstFreeMean=Math.Max(worstFreeMean,freeTotal);
            if(rowTotal>worstRowMean){worstRowMean=rowTotal;witnessRowMean=(int[])row.Clone();}
            if(prescribed>4){badRows++;if(witnessRow==null)witnessRow=(int[])row.Clone();}
            int[] col=Enumerable.Repeat(-1,60).ToArray();bool match=true;
            for(int i=0;i<60;i++)if(!augment(i,table,col,new bool[60])){match=false;break;}
            if(!match)badMatching++;
            int value=Assignment(table,60);
            if(value>worstMean){worstMean=value;witnessMean=(int[])row.Clone();}
            if(lo>=4){tight++;hardRowSum=Math.Max(hardRowSum,rowTotal);}
            if(lo>worst){worst=lo;witness=(int[])row.Clone();}
            if(lo>4)failed++;
            return;
        }
        int jv=order[depth],forbidden=0,forced=0;
        for(int i=0;i<10;i++){
            if((adj[jv]&(1<<i))!=0)forbidden|=row[i];
            if(used[i]==3)forbidden|=1<<i;
            else if(3-used[i]>10-depth-1)forced|=1<<i;
        }
        foreach(int t in triples) {
            if((forbidden&t)!=0 || (forced&t)!=forced)continue;
            bool canon=true;foreach(int g in stab)if(images[g][t]<t){canon=false;break;}
            if(!canon)continue;
            int[] next=stab.Length==1?stab:stab.Where(g=>images[g][t]==t).ToArray();
            row[jv]=t;
            for(int i=0;i<10;i++)used[i]+=(t>>i)&1;
            Search(depth+1,next);
            for(int i=0;i<10;i++)used[i]-=(t>>i)&1;
            row[jv]=0;
        }
    }
    static void Perm(int depth,int mask,int[] v,List<int[]> all,int[,] id) {
        if(depth==5){
            int[] perm=new int[10];for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)perm[id[i,j]]=id[v[i],v[j]];
            int[] table=new int[1024];
            for(int s=0;s<1024;s++)for(int i=0;i<10;i++)if((s&(1<<i))!=0)table[s]|=1<<perm[i];
            all.Add(table);return;
        }
        for(int i=0;i<5;i++)if((mask&(1<<i))==0){v[depth]=i;Perm(depth+1,mask|(1<<i),v,all,id);}
    }
    public static string Run() {
        int[,] id=new int[5,5];List<int> pairs=new List<int>();
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){id[i,j]=id[j,i]=pairs.Count;pairs.Add((1<<i)|(1<<j));}
        adj=pairs.Select(s=>Enumerable.Range(0,10).Where(k=>(s & pairs[k])==0).Sum(k=>1<<k)).ToArray();
        pop=new int[1024];for(int i=1;i<1024;i++)pop[i]=1+pop[i&(i-1)];
        var ts=new List<int>();var hs=new List<int>();
        for(int m=0;m<1024;m++){
            int e=Enumerable.Range(0,10).Where(k=>(m&(1<<k))!=0).Sum(k=>pop[m&adj[k]]);
            if(pop[m]==3 && e==0)ts.Add(m);
            if(pop[m]==5 && e==4)hs.Add(m);
        }
        five=Enumerable.Range(0,1024).Where(k=>pop[k]==5).ToArray();internalE=new int[1024];foreach(int t in five)internalE[t]=Enumerable.Range(0,10).Where(k=>(t&(1<<k))!=0).Sum(k=>pop[t&adj[k]])/2;maxTrade4=maxTrade2=maxTrade1=maxTrade16=maxTieEnergy=0;
        triples=ts.ToArray();halves=hs.ToArray();List<int[]> group=new List<int[]>();
        Perm(0,0,new int[5],group,id);images=group.ToArray();
        var rest=Enumerable.Range(0,10).ToList();int selected=0;
        order=new int[10];
        for(int i=0;i<10;i++){int j=rest.OrderByDescending(k=>pop[adj[k]&selected]).First();order[i]=j;rest.Remove(j);selected|=1<<j;}
        row=new int[10];used=new int[10];visited=complete=failed=0;worst=tight=badRows=badMatching=worstMean=worstRowMean=worstFreeMean=0;witnessRow=null;
        ratioN=1;ratioD=1;hardRowSum=0;
        Search(0,Enumerable.Range(0,group.Count).ToArray());
        return "{\"nodos\":"+visited+",\"interfaces\":"+complete+",\"sin_testigo_de_coste_tres_o_menos\":"+tight+",\"fallos_de_cuatro\":"+failed+",\"maximo_del_minimo\":"+worst+",\"con_fila_prescrita_que_falla\":"+badRows+",\"sin_acoplamiento_puntual\":"+badMatching+",\"max_suma_asignacion\":"+worstMean+",\"max_filas_en_interfaz_ajustada\":"+hardRowSum+",\"cuota_libre_critica\":["+ratioN+","+ratioD+"],\"campo_16\":"+maxTrade16+",\"energia_en_empate_libre\":"+maxTieEnergy+",\"retorno_con_campo_4_2_1\":["+maxTrade4+","+maxTrade2+","+maxTrade1+"],\"max_suma_mejor_mitad_libre\":"+worstFreeMean+",\"max_suma_minimos_fila\":"+worstRowMean+",\"ejemplo_media_filas\":["+string.Join(",",witnessRowMean)+"],\"ejemplo_fila\":["+string.Join(",",witnessRow??new int[0])+"],\"ejemplo_media\":["+string.Join(",",witnessMean)+"],\"testigo\":["+string.Join(",",witness)+"]}";
    }
}
