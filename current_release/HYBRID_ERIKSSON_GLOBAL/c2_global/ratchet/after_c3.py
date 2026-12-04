from probe import F,LO,HI
import replay_cubic
import density_moments
import ratchet_receipts
if __name__=="__main__":
    replay_cubic.check_cube("c3w240c",F(3,125),LO,HI)
    density_moments.main()
    ratchet_receipts.main()

