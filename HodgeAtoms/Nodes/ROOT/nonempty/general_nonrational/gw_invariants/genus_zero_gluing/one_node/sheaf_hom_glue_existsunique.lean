module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- For a section of `F` over `W`, the values of the `θ` at the chosen
sections are the restrictions of a unique section of the sheaf `X`
over `W`. -/
theorem sheafHomGlue_existsUnique {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (πF : F ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (sec : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback πF (yoneda.map (f i))).obj
        (op (pullback (πF.app (op W) x) (f i))))
    (hmem : ∀ (W : Scheme.{u}) (x : F.obj (op W)),
      Sieve.ofArrows (fun i => pullback (πF.app (op W) x) (f i))
        (fun i => pullback.fst (πF.app (op W) x) (f i)) ∈ Scheme.fppfTopology W)
    (hcompat : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i j : ι),
      X.map (pullback.fst (pullback.fst (πF.app (op W) x) (f i))
          (pullback.fst (πF.app (op W) x) (f j))).op
          ((θ i).app _ (sec W x i)) =
        X.map (pullback.snd (pullback.fst (πF.app (op W) x) (f i))
          (pullback.fst (πF.app (op W) x) (f j))).op
          ((θ j).app _ (sec W x j))) :
    ∀ (W : Scheme.{u}) (x : F.obj (op W)), ∃! t : X.obj (op W),
      ∀ i, X.map (pullback.fst (πF.app (op W) x) (f i)).op t =
        (θ i).app _ (sec W x i) := by
  intro W x
  have hX' : Presieve.IsSheaf Scheme.fppfTopology X :=
    (isSheaf_iff_isSheaf_of_type _ _).1 hX
  have hshW := hX'.isSheafFor _ (hmem W x)
  refine (Presieve.isSheafFor_arrows_iff_pullbacks X
    (fun i => pullback.fst (πF.app (op W) x) (f i))).1 hshW _ ?_
  intro i j
  exact hcompat W x i j

end HodgeAtoms
