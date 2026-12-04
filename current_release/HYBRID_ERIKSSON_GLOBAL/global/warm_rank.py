from rank_master import *
os.environ["HYBRID_WARM"]="yes"
master(sys.argv[1],F(sys.argv[2]),int(sys.argv[3]))
