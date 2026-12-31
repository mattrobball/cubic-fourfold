module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.group_cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.generic_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.smooth_extension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.EtaleLocalStructure
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import StacksFrontier.RingTheory.Valuation.Criteria
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusFibre
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

/-- A generic section extends over a smooth affine group if it extends at the
unit and its local extensions are closed under taking products. -/
theorem extend_section_of_mul
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (T : Grp (Over (Spec (.of R)))) [IsCommMonObj T.X]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [GeometricallyConnected T.X.hom]
    {I : SchemePresheaf.{u}} (hI : Presieve.IsSheaf Scheme.fppfTopology I)
    (q : I ⟶ yoneda.obj T.X.left) (hsep : Stack.IsSeparatedHom q)
    (π : Stack.EtalePresentation I)
    (hun : FormallyUnramified (yoneda.preimage (π.a ≫ q)))
    (hlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)))
    (e : Spec (.of R) ⟶ T.X.left) (he : e ≫ T.X.hom = 𝟙 _)
    (eps : yoneda.obj (Spec (.of R)) ⟶ I) (heps : eps ≫ q = yoneda.map e) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := pullback.fst T.X.hom j
    ∀ (s : yoneda.obj (pullback T.X.hom j) ⟶ I), s ≫ q = yoneda.map r →
      yoneda.map j ≫ eps =
        yoneda.map (pullback.lift (j ≫ e) (𝟙 (Spec (.of K))) (by simp [he])) ≫ s →
    let lifts := fun (D : Over (Spec (.of R))) (a : D ⟶ T.X) =>
      ∃ m : yoneda.obj D.left ⟶ I, m ≫ q = yoneda.map a.left ∧
        ∀ (Y : Scheme.{u}) (u : Y ⟶ D.left) (v : Y ⟶ pullback T.X.hom j),
          u ≫ a.left = v ≫ r → yoneda.map u ≫ m = yoneda.map v ≫ s
    (∀ (D : Over (Spec (.of R))) (a b : D ⟶ T.X), lifts D a → lifts D b → lifts D (a * b)) →
    ∃ n : yoneda.obj T.X.left ⟶ I, n ≫ q = 𝟙 _ ∧ yoneda.map r ≫ n = s := by
  intro j r s hs hcomp lifts hmul
  have : IsIntegrallyClosed R := Stacks.valuationRing_isIntegrallyClosed R
  have : Stacks.AlgebraicGeometry.IsNormal (Spec (.of R)) :=
    Stacks.AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed R
  have : GeometricallyIrreducible T.X.hom :=
    Stacks.AlgebraicGeometry.geometricallyIrreducible_of_geometricallyConnected_of_smooth
      T.X.hom inferInstance
  have : Flat j := Stacks.AlgebraicGeometry.flat_Spec_map_algebraMap_of_isFractionRing R K
  obtain ⟨Q, c, m, hc, _, hm, hsurj, hgen⟩ :=
    exists_etale_extension_over_smooth_family (K := K) T.X.hom q hsep π hun hlft e he
      eps heps s hs hcomp
  let Q' := Over.mk (c ≫ T.X.hom)
  let C : Q' ⟶ T.X := Over.homMk c
  have : Etale C.left := hc
  obtain ⟨D, x, y, hsm, hj⟩ := groupScheme_product_cover T C hsurj
  have lift (w : D ⟶ Q') : lifts D (w ≫ C) := by
    refine ⟨yoneda.map w.left ≫ m, ?_, ?_⟩
    · rw [Category.assoc, hm, ← yoneda.map_comp]
      rfl
    · intro Y u v huv
      have heq : (u ≫ w.left) ≫ c = v ≫ r := (Category.assoc _ _ _).trans huv
      let l := pullback.lift (u ≫ w.left) v heq
      have hl : l ≫ pullback.fst c r = u ≫ w.left := pullback.lift_fst _ _ _
      have hl' : l ≫ pullback.snd c r = v := pullback.lift_snd _ _ _
      change yoneda.map (pullback.fst c r) ≫ m = yoneda.map (pullback.snd c r) ≫ s at hgen
      calc
        _ = yoneda.map (u ≫ w.left) ≫ m := by rw [yoneda.map_comp, Category.assoc]
        _ = yoneda.map l ≫ yoneda.map (pullback.fst c r) ≫ m := by
          rw [← Category.assoc, ← yoneda.map_comp, hl]
        _ = yoneda.map v ≫ s := by rw [hgen, ← Category.assoc, ← yoneda.map_comp, hl']
  obtain ⟨n, hn, hgeneric⟩ := hmul D _ _ (lift x) (lift y)
  obtain ⟨n', hn', _, hrestrict⟩ := Stack.descend_lift_of_generic j
    ⟨_, j.genericPoint_eq_of_flat⟩ T.X.hom ((x ≫ C) * (y ≫ C)).left hI q hsep s n hn hgeneric
  exact ⟨n', hn', hrestrict⟩

end HodgeAtoms
