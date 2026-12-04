from run_lean import *
def main():
    for m in sys.argv[1:]:
        run(m);print(m,flush=True)
if __name__=="__main__":main()

