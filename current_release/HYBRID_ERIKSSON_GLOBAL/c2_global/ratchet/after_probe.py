from probe import OUT
import independent_offers
import independent_gate
import replay488
if __name__=="__main__":
    assert (OUT/"global488_primal.npz").is_file()
    independent_gate.main()
    independent_offers.inspect()
    replay488.main()

