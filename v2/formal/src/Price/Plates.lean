import Price.Plates.H000
import Price.Plates.H010
import Price.Plates.H020
import Price.Plates.H030
import Price.Plates.H040
import Price.Plates.H050
import Price.Plates.H060
import Price.Plates.H070
import Price.Plates.H080
import Price.Plates.H090
import Price.Plates.H100
import Price.Plates.H110
import Price.Plates.H120
import Price.Plates.H130
import Price.Plates.H140
import Price.Plates.H150
import Price.Plates.H160
import Price.Plates.H170
import Price.Plates.H180
import Price.Plates.H190
import Price.Plates.H200
import Price.Plates.H210
import Price.Plates.H220
import Price.Plates.H230
import Price.Plates.H240
import Price.Plates.H250
import Price.Plates.H260
import Price.Plates.H270
import Price.Plates.H280
import Price.Plates.H290
import Price.Plates.H300
import Price.Plates.H310
import Price.Plates.H320
import Price.Plates.H330
import Price.Plates.H340
import Price.Plates.H350
import Price.Plates.H360
import Price.Plates.H370
import Price.Plates.H380
import Price.Plates.H390
import Price.Plates.H400
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def page : Sheet := (combine 200 (combine 100 (combine 50 (combine 20 (combine 10 band000 band010) (combine 30 band020 (combine 40 band030 band040))) (combine 70 (combine 60 band050 band060) (combine 80 band070 (combine 90 band080 band090)))) (combine 150 (combine 120 (combine 110 band100 band110) (combine 130 band120 (combine 140 band130 band140))) (combine 170 (combine 160 band150 band160) (combine 180 band170 (combine 190 band180 band190))))) (combine 300 (combine 250 (combine 220 (combine 210 band200 band210) (combine 230 band220 (combine 240 band230 band240))) (combine 270 (combine 260 band250 band260) (combine 280 band270 (combine 290 band280 band290)))) (combine 350 (combine 320 (combine 310 band300 band310) (combine 330 band320 (combine 340 band330 band340))) (combine 380 (combine 360 band350 (combine 370 band360 band370)) (combine 390 band380 (combine 400 band390 band400))))))
theorem complete : Proof 0 410 page :=
  (join (join (join (join (join band000_correct band010_correct) (join band020_correct (join band030_correct band040_correct))) (join (join band050_correct band060_correct) (join band070_correct (join band080_correct band090_correct)))) (join (join (join band100_correct band110_correct) (join band120_correct (join band130_correct band140_correct))) (join (join band150_correct band160_correct) (join band170_correct (join band180_correct band190_correct))))) (join (join (join (join band200_correct band210_correct) (join band220_correct (join band230_correct band240_correct))) (join (join band250_correct band260_correct) (join band270_correct (join band280_correct band290_correct)))) (join (join (join band300_correct band310_correct) (join band320_correct (join band330_correct band340_correct))) (join (join band350_correct (join band360_correct band370_correct)) (join band380_correct (join band390_correct band400_correct))))))
#print axioms complete
end L128.Bound23.Price.Atlas
