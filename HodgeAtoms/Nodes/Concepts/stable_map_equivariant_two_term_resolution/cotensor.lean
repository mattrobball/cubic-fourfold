module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cotensor_local
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cotensor_regular

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti (ComoduleCat)
open TauCeti.Comodule
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The coaction as a natural transformation from the underlying vector space functor on comodules to its composite with tensoring by the coalgebra. -/
def comoduleCoactionTransformation (K H : Type) [Field K] [AddCommMonoid H] [Module K H]
    [Coalgebra K H] :
    letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
    let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
    U ⟶ U ⋙ tensorRight (ModuleCat.of K H) :=
  { app := fun V => ModuleCat.homEquiv.symm (coact (R := K) (C := H) (M := V))
    naturality := by
      intro V W k
      apply ModuleCat.hom_ext
      exact k.map_coact.symm }

set_option backward.isDefEq.respectTransparency false in
/-- For a functor on vector spaces with a natural coaction, suppose the coaction identifies locally with comultiplication under jointly conservative restrictions preserving equalizers. Then the equalizer of the two coactions on comodules is locally the given scalar extension, and on the regular comodule recovers the object with the prescribed local comultiplication maps. -/
theorem comoduleDescentOfCoaction
    {K H : Type} [Field K] [AddCommMonoid H] [Module K H] [Coalgebra K H]
    {C : Type*} [Category C] [HasEqualizers C] {J : Type*} {E : J → Type*}
    [∀ j, Category (E j)] (P : ∀ j, C ⥤ E j)
    [∀ j, PreservesLimitsOfShape WalkingParallelPair (P j)]
    (hp : JointlyReflectIsomorphisms P) (X : C) (N : ModuleCat.{0} K ⥤ C)
    (G : ∀ j, ModuleCat.{0} K ⥤ E j) :
    letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
    let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
    let R := tensorRight (ModuleCat.of K H)
    let Δ := Coalgebra.comul (R := K) (A := H)
    ∀ (δ : N ⟶ R ⋙ N) (i : X ⟶ N.obj (ModuleCat.of K H))
      (b : ∀ j, (G j).obj (ModuleCat.of K H) ≅ (P j).obj X)
      (e : ∀ j, R ⋙ G j ≅ N ⋙ P j),
      (∀ j, (b j).hom ≫ (P j).map i =
        (G j).map (ModuleCat.ofHom Δ) ≫ (e j).hom.app (ModuleCat.of K H)) →
      (∀ j (V : ModuleCat.{0} K), (e j).hom.app V ≫ (P j).map (δ.app V) =
        (G j).map (ModuleCat.ofHom ((TensorProduct.assoc K V H H).symm.toLinearMap ∘ₗ
          Δ.lTensor V)) ≫ (e j).hom.app (R.obj V)) →
      let f : U ⋙ N ⟶ U ⋙ R ⋙ N :=
        Functor.whiskerRight (comoduleCoactionTransformation K H) N
      let F := equalizer f (Functor.whiskerLeft U δ)
      Nonempty (F.obj (ComoduleCat.regular K H) ≅ X) ∧
        ∀ j, Nonempty (F ⋙ P j ≅ U ⋙ G j) := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
  intro U R Δ δ i b e hi hδ f F
  let g := Functor.whiskerLeft U δ
  have hf (j : J) (V : ComoduleCat.{0,0,0} K H) :
      (e j).hom.app (U.obj V) ≫ (P j).map (f.app V) =
      (G j).map (ModuleCat.ofHom ((coact (R := K) (C := H) (M := V)).rTensor H)) ≫
        (e j).hom.app (R.obj (U.obj V)) :=
    ((e j).hom.naturality ((comoduleCoactionTransformation K H).app V)).symm
  constructor
  · exact comoduleDescentRegular P hp f g X G i b
      (fun j => (e j).app (ModuleCat.of K H))
      (fun j => (e j).app (R.obj (ModuleCat.of K H))) hi
      (fun j => hf j (ComoduleCat.regular K H)) (fun j => hδ j (ModuleCat.of K H))
  · intro j
    exact comoduleDescentTrivialization f g (P j) (G j)
      (Functor.isoWhiskerLeft U (e j)) (fun V => (e j).app (R.obj (U.obj V)))
      (hf j) (fun V => hδ j (U.obj V))

end HodgeAtoms
