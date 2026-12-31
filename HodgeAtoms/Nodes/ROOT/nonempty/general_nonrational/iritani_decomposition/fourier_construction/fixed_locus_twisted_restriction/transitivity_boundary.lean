module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_descent_compat

public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory


/-- A change of both presentations extends to an isomorphism on the
shifted pullback, compatible with transitivity and the middle arrow. -/
theorem bigJFixed_transitivity_boundary
    {Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {f : StackInGroupoids.Hom Y B} {h : StackInGroupoids.Hom B (schemeStack S)}
    {hY : IsDeligneMumford Y} {hB : IsAlgebraicStack B}
    {hS : IsAlgebraicStack (schemeStack S)}
    {F F' : RelativeDmCotangentPresentation f}
    {K K' : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite f h hY hB hS F K)
    (V : StackCotangentTransitivityForComposite f h hY hB hS F' K') :
    ∃ i : U.pullback⟦(1 : ℤ)⟧ ≅ V.pullback⟦(1 : ℤ)⟧,
      U.transitivity ≫ i.hom = (dmCotangentIdentitySquareIso hY hB f F F').hom ≫ V.transitivity ∧
      i.hom ≫ V.middle = U.middle ≫
        (dmCotangentIdentitySquareIso hY hS (f.vcomp h) K K').hom⟦(1 : ℤ)⟧' := by
  let r := dmCotangentIdentitySquareIso hY hB f F F'
  let a := dmCotangentIdentitySquareIso hY hS (f.vcomp h) K K'
  let e := Bicategory.leftUnitor (a := Y.toSchPseudofunctor) (b := B.toSchPseudofunctor) f ≪≫
    (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := B.toSchPseudofunctor) f).symm
  let t := Bicategory.leftUnitor (a := Y.toSchPseudofunctor)
    (b := (schemeStack S).toSchPseudofunctor) (f.vcomp h)
  let m := relativeDmCotangentChangeBaseMap h t U.chartComparison hY hB hS
  let n := relativeDmCotangentChangeBaseMap h t V.chartComparison hY hB hS
  have sq : m ≫ r.hom = a.hom ≫ n := by
    have hc : a.hom ≫ n ≫ (dmCotangentIdentitySquareIso hY hB f F' F').hom = m ≫ r.hom :=
      relativeDmCotangentChangeBaseMap_compare_lifts hY hB hS (f.vcomp h) f f f h t t e e t
        K K' F F' F' U.chartComparison V.chartComparison
    rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at hc
    exact hc.symm
  let c := (shiftFunctor _ (1 : ℤ)).mapIso a
  have hc : U.boundary ≫ r.hom⟦(1 : ℤ)⟧' = c.hom ≫ V.boundary := by
    rw [U.boundary_eq, V.boundary_eq, Preadditive.neg_comp, Preadditive.comp_neg]
    have eq := congrArg (shiftFunctor _ (1 : ℤ)).map sq
    rw [Functor.map_comp, Functor.map_comp] at eq
    exact congrArg Neg.neg eq
  obtain ⟨b,hb,hd⟩ := complete_distinguished_triangle_morphism₂ _ _ U.distinguished V.distinguished
    r.hom c.hom hc
  let q : Triangle.mk U.transitivity U.middle U.boundary ⟶ Triangle.mk V.transitivity V.middle V.boundary :=
    ⟨r.hom,b,c.hom,hb,hd,hc⟩
  have : IsIso b := isIso₂_of_isIso₁₃ q U.distinguished V.distinguished
    (show IsIso r.hom by infer_instance) (show IsIso c.hom by infer_instance)
  exact ⟨asIso b,hb,hd.symm⟩


end HodgeAtoms.Stack

