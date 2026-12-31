module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_realization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Changing a derived marking by an equivariant isomorphism preserves
compatibility with the original termwise linearizations. -/
theorem cochainPresentationCompatSquare_remark
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (d d' : EquivariantActionGroupoidDescent S G hX a K hG (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (l : ∀ j, DmStackModuleLinearization S G hX a hG ht (C.X j))
    (n : ∀ j : ℤ, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hG).map (C.d j (j + 1)) ≫ (l (j + 1)).lin.hom =
      (l j).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d j (j + 1)))
    (m : DerivedCategory.Q.obj C ≅ K) (e : K ≅ K)
    (he : IsEquivariantDerivedHom hX a d d' e.hom)
    (hs : CochainPresentationCompatSquare hX a hG ht d C l n m) :
    CochainPresentationCompatSquare hX a hG ht d' C l n (m ≪≫ e) := by
  have w := (isEquivariantDerivedHom_iff ..).mp he
  rw [CochainPresentationCompatSquare_iff] at hs ⊢
  dsimp only at hs ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.map_comp, Category.assoc,
    id_eq, dmStackDerivedPullback] at w hs ⊢
  rw [← Category.assoc _ d'.descentIso.hom, w, Category.assoc, ← Functor.map_comp_assoc,
    e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hs

/-- For the split torus action on stable maps, two descent structures
inducing the same cohomology maps are equivariantly isomorphic. -/
theorem stableMapDescentIsoOfHomology
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let a := act.descendedAction
    ∀ (hM : IsDeligneMumford M.X)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (K : DerivedCategory (DifferentialStackModules M.X))
      (dK dE : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (_ : ∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map dK.descentIso.hom =
        (DerivedCategory.homologyFunctor _ j).map dE.descentIso.hom),
      ∃ e : K ≅ K, IsEquivariantDerivedHom hM a dK dE e.hom := by
  refine fun hM hG ht K dK dE eq => ?_
  have hid : IsEquivariantDerivedHom hM act.descendedAction dE dE (𝟙 K) := by
    rw [isEquivariantDerivedHom_iff]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  obtain ⟨f, _, _, hf, _, he, _⟩ := stableMapFibreAverage Y T hT n β act hM hG ht K K K K
    dK dE dE dE (𝟙 K) (𝟙 K) (𝟙 K) (𝟙 K) hid hid rfl
    (fun j => by simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using (eq j).symm)
    (fun j => by simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using (eq j).symm)
  have : IsIso f := (DerivedCategory.isIso_iff _ f).mpr fun j => by
    rw [hf j, CategoryTheory.Functor.map_id]
    infer_instance
  exact ⟨asIso f, he⟩

/-- A perfect complex of amplitude in degrees minus one and zero with
a prescribed action descent admits a compatible two-term resolution. -/
theorem stableMapRelativeTwoTerm
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let a := act.descendedAction
    ∀ (hM : IsDeligneMumford M.X)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (K : DerivedCategory (DifferentialStackModules M.X))
      (dK : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (_ : PerfectAmplitudeComplex M.X hM K),
      ∃ (P : GlobalTwoTermPresentation M.X hM K)
        (lin : EquivariantTwoTermLinearization S T.X hM a K P hG),
        EquivariantTwoTermLinearization.PresentationSquare S T.X hM lin
          (smallEtaleHasDerivedCategory _) dK := by
  refine fun hM hG ht K dK hp => ?_
  have hm (j : ℤ) : Mono ((DerivedCategory.homologyFunctor _ j).map (biprod.lift (𝟙 K) (𝟙 K))) := by
    have w : (DerivedCategory.homologyFunctor _ j).map (biprod.lift (𝟙 K) (𝟙 K)) ≫
        (DerivedCategory.homologyFunctor _ j).map biprod.fst = 𝟙 _ := by
      rw [← Functor.map_comp, biprod.lift_fst, CategoryTheory.Functor.map_id]
    exact mono_of_mono_fac w
  obtain ⟨d, C, l, diff, mark, hq, hb, hs, eq⟩ := stableMapFibreRealization Y T hT n β act
    hM hG ht K K K dK dK (𝟙 K) (𝟙 K) hm hp dK.descentIso.hom dK.descentIso.isIso_hom
    (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  obtain ⟨e, he⟩ := stableMapDescentIsoOfHomology Y T hT n β act hM hG ht K d dK eq
  exact stableMapEquivariantTwoTermResolution Y T hT n β act K ht dK C l diff (mark ≪≫ e)
    hq hb hp (cochainPresentationCompatSquare_remark hM act.descendedAction hG ht d dK
      C l diff mark e he hs)

end HodgeAtoms
