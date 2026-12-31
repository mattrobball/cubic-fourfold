module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Chart compatibility computation: the chart of an open `U'` of `X`, applied to a
`T`-point of `U'`, is the composite with the open immersion. -/
theorem geometricPointZariskiLift_pt_comp (X : Scheme.{u})
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X)) (U' : X.Opens)
    (s : (ofAlgSpace (((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U').V)).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of y.K))⟩) :
    pt (yoneda.obj X) ((((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U').v.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj s) =
      pt (yoneda.obj U'.toScheme) s ≫ U'.ι := by
  set chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object with hchartdef
  set G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v
    chart.isEtale with hGdef
  have hchartv : chart.v =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor :=
    schemeEtaleComparisonFunctor_id_obj_v X
  have hFv : (G.obj U').v = (ofPresheafHom (yoneda.map U'.ι)).vcomp
      (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) := by
    have h1 : (G.obj U').v = (ofPresheafHom (yoneda.map U'.ι)).vcomp chart.v :=
      zariskiRestrictionObj_v (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale U'
    rw [h1, hchartv]
  obtain ⟨⟨l⟩⟩ := s
  rw [hFv]
  rfl

/-- Every lift of the geometric point to the chart of an open `U'` has second
component a factorisation of the point map through the open immersion. -/
theorem geometricPointZariskiLift_snd_comp (X : Scheme.{u})
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X)) (U' : X.Opens)
    (w : geometricPointEtaleFiberValue y.point ((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U')) :
    pt (yoneda.obj U'.toScheme) w.snd ≫ U'.ι = (pt (yoneda.obj X) ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Spec (CommRingCat.of y.K)))))) := by
  have heq := eq_of_hom_schemeFibre w.iso.hom
  have hpt := congrArg (fun a => pt (yoneda.obj X) a) heq
  have h2 := geometricPointZariskiLift_pt_comp X y U' w.snd
  exact h2.symm.trans hpt.symm
  

/-- A factorisation of the point map through an open `U'` gives a lift of the
geometric point to the chart of `U'` with that second component. -/
theorem geometricPointZariskiLift_exists_of_comp (X : Scheme.{u})
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X)) (U' : X.Opens)
    (l : Spec (CommRingCat.of y.K) ⟶ U'.toScheme) (hl : l ≫ U'.ι = (pt (yoneda.obj X) ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Spec (CommRingCat.of y.K))))))) :
    ∃ w : geometricPointEtaleFiberValue y.point ((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U'),
      pt (yoneda.obj U'.toScheme) w.snd = l := by
  have heq : (((Functor.const (Discrete Unit)).obj ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of y.K))))))).obj ⟨PUnit.unit⟩) = (((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U').v.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up ⟨l⟩) := by
    apply ULift.ext
    apply Discrete.ext
    show pt (yoneda.obj X) (((Functor.const (Discrete Unit)).obj ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of y.K))))))).obj ⟨PUnit.unit⟩) = pt (yoneda.obj X) ((((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U').v.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up ⟨l⟩))
    rw [geometricPointZariskiLift_pt_comp X y U' (ULift.up ⟨l⟩)]
    exact hl.symm
  exact ⟨⟨⟨PUnit.unit⟩, ULift.up ⟨l⟩, eqToIso heq⟩, rfl⟩
  

/-- Lifts of a geometric point to the chart of an open are unique, since the open
immersion is a monomorphism. -/
theorem geometricPointZariskiLift_subsingleton (X : Scheme.{u})
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X)) (U' : X.Opens) :
    Subsingleton (geometricPointEtaleFiberValue y.point ((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U')) := by
  refine ⟨fun w1 w2 => ?_⟩
  obtain ⟨a1, b1, i1⟩ := w1
  obtain ⟨a2, b2, i2⟩ := w2
  obtain rfl : a1 = a2 := Subsingleton.elim _ _
  have hb : pt (yoneda.obj U'.toScheme) b1 = pt (yoneda.obj U'.toScheme) b2 := by
    have h1 := geometricPointZariskiLift_snd_comp X y U' ⟨a1, b1, i1⟩
    have h2 := geometricPointZariskiLift_snd_comp X y U' ⟨a1, b2, i2⟩
    exact (cancel_mono U'.ι).mp (h1.trans h2.symm)
  obtain rfl : b1 = b2 := by
    apply ULift.ext
    apply Discrete.ext
    exact hb
  obtain rfl : i1 = i2 := Iso.ext
    (CategoryTheory.Discrete.hom_eq (f := i1.hom) (g := i2.hom))
  rfl
  

/-- A lift of the geometric point to the chart of an open exists exactly when the
underlying point lies in the open. -/
theorem geometricPointZariskiLift_nonempty_iff (X : Scheme.{u})
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X)) (U' : X.Opens) :
    Nonempty (geometricPointEtaleFiberValue y.point ((zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v) (((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale)).obj U')) ↔
      (((pt (yoneda.obj X) ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Spec (CommRingCat.of y.K)))))) : Spec (CommRingCat.of y.K) ⟶ X).base (IsLocalRing.closedPoint y.K)) ∈ U' := by
  constructor
  · rintro ⟨w⟩
    have h := geometricPointZariskiLift_snd_comp X y U' w
    have hξ := congrArg (fun f : Spec (CommRingCat.of y.K) ⟶ X =>
      f.base (IsLocalRing.closedPoint y.K)) h
    have hmem : ((pt (yoneda.obj U'.toScheme) w.snd ≫ U'.ι).base
        (IsLocalRing.closedPoint y.K)) ∈ U' := by
      show U'.ι.base ((pt (yoneda.obj U'.toScheme) w.snd).base
        (IsLocalRing.closedPoint y.K)) ∈ U'
      exact ((pt (yoneda.obj U'.toScheme) w.snd).base
        (IsLocalRing.closedPoint y.K)).property
    exact hξ.symm ▸ hmem
  · intro hmem
    set TXa : Spec (CommRingCat.of y.K) ⟶ X := (pt (yoneda.obj X) ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of y.K))))))) with hTXdef
    have hlrange : Set.range ⇑TXa ⊆ Set.range ⇑U'.ι := by
      rintro _ ⟨η, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hspec : η ⤳ IsLocalRing.closedPoint y.K :=
        IsLocalRing.specializes_closedPoint η
      have hmap : TXa.base η ⤳ TXa.base (IsLocalRing.closedPoint y.K) :=
        hspec.map TXa.continuous
      exact hmap.mem_open U'.isOpen hmem
    have hl : IsOpenImmersion.lift U'.ι TXa hlrange ≫ U'.ι = TXa :=
      IsOpenImmersion.lift_fac U'.ι TXa hlrange
    obtain ⟨w, -⟩ := geometricPointZariskiLift_exists_of_comp X y U'
      (IsOpenImmersion.lift U'.ι TXa hlrange) hl
    exact ⟨w⟩

end HodgeAtoms.SchemeEtaleZariski
