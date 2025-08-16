data Int where

data List a where 
  Nil  :: forall a. List a 
  Cons :: forall a. Int -> List a -> List a 


head :: forall a. List a -> Int 
head lst = case lst of 
             Cons x y -> x

tail lst = case lst of 
             Cons x y -> y 
