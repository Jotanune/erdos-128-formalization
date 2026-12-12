import Chambers.TicketData
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
def v220 : Ticket := ticketData% "data/chambers/t220.bin"
def v221 : Ticket := ticketData% "data/chambers/t221.bin"
def v222 : Ticket := ticketData% "data/chambers/t222.bin"
def v223 : Ticket := ticketData% "data/chambers/t223.bin"
def v224 : Ticket := ticketData% "data/chambers/t224.bin"
def v225 : Ticket := ticketData% "data/chambers/t225.bin"
def basisC : Array Ticket := #[v220,v221,v222,v223,v224,v225]
def binC (i : ℕ) := basisC[i]?.getD default
end L128.Bound23.Price.Chambers
