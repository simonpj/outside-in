
data Int where 
 Z :: Int
 S :: Int -> Int 

data Exp t where 
  Lit :: forall t. (t ~ Int) => Int -> Exp t 
  

size :: forall a. Exp a -> Int 
size e = case e of 
           Lit n -> n 

size1 :: forall a. Exp a -> a 
size1 e = case e of 
           Lit n -> n 