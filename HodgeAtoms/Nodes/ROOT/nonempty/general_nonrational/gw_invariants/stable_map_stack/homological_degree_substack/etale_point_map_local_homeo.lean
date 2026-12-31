module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.local_product_chart
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
local notation "B" => Spec (CommRingCat.of ℂ)

/-- Two complex points with the same underlying scheme point are equal: their stalk
homomorphisms are both the unique local `ℂ`-algebra retraction of the stalk at that
point (the residue field is `ℂ`, the scheme being locally of finite type over `ℂ`). -/
private lemma point_eq_of_underlying_eq {S : Over B} [AlgebraicGeometry.LocallyOfFiniteType S.hom]
    {z w : Point ℂ S} (h : z.underlying = w.underlying) : z = w := by
  classical
  have hcomp : ∀ u : Point ℂ S, u.stalkHom.hom.comp
        (S.hom.stalkMap u.underlying).hom =
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (u.left ≫ S.hom)).hom := by
    intro u
    have h1 := AlgebraicGeometry.Scheme.stalkClosedPointTo_comp u.left S.hom
    have h2 := congrArg CommRingCat.Hom.hom h1.symm
    simp only [CommRingCat.hom_comp] at h2
    exact h2
  have hθw : Function.Bijective
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom := by
    have hw : w.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) :=
      w.w
    rw [hw]
    have h1 : AlgebraicGeometry.Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of ℂ))) =
        (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom := by
      show AlgebraicGeometry.Scheme.Hom.stalkMap (𝟙 (Spec (CommRingCat.of ℂ))) _ ≫
          (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom = _
      rw [show AlgebraicGeometry.Scheme.Hom.stalkMap (𝟙 (Spec (CommRingCat.of ℂ)))
          (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = 𝟙 _ from
        AlgebraicGeometry.Scheme.Hom.stalkMap_id _ _]
      exact Category.id_comp (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
    rw [h1]
    exact ConcreteCategory.bijective_of_isIso (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
  have hcastcomp : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
        z.stalkHom.hom).comp (S.hom.stalkMap w.underlying).hom =
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom := by
    have hσ : (S.hom.stalkMap w.underlying).hom =
        cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+*
          S.left.presheaf.stalk x) h) (S.hom.stalkMap z.underlying).hom := by
      rw [eq_comm, cast_eq_iff_heq]
      congr 1
      · exact congrArg _ (congrArg (fun x => S.hom x) h)
      · exact congrArg _ h
      · congr
    have hcompcast : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
          z.stalkHom.hom).comp
        (cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+*
          S.left.presheaf.stalk x) h) (S.hom.stalkMap z.underlying).hom) =
        cast (congrArg (fun x => (Spec (CommRingCat.of ℂ)).presheaf.stalk (S.hom x) →+* ℂ) h)
          (z.stalkHom.hom.comp (S.hom.stalkMap z.underlying).hom) := by
      rw [eq_comm, cast_eq_iff_heq]
      congr 1
      · exact congrArg (fun o : CommRingCat => ↥o)
          (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
      · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
      · congr 1
        · exact congrArg (fun o : CommRingCat => ↥o)
            (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
        · congr 1
          · exact congrArg (fun o : CommRingCat => ↥o)
              (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
          · congr 1
            · exact congrArg (fun o : CommRingCat => ↥o)
                (congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h))
            · congr 1
              exact congrArg ((Spec (CommRingCat.of ℂ)).presheaf.stalk) (congrArg (fun x => S.hom x) h)
      · congr 1
        · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
        · congr 1
          · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
          · congr
      · exact (cast_heq _ _).symm
      · exact (cast_heq _ _).symm
    have hwz : z.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := z.w
    have hww : w.left ≫ S.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := w.w
    rw [hσ, hcompcast, hcomp z]
    apply cast_eq_iff_heq.mpr
    congr 2
    · exact congrArg (fun x => S.hom x) h
    · exact hwz.trans hww.symm
  have huniq : (cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h)
      z.stalkHom.hom) = w.stalkHom.hom := by
    set ψ₁ := cast (congrArg (fun x => S.left.presheaf.stalk x →+* ℂ) h) z.stalkHom.hom with hψ₁def
    set ψ₂ := w.stalkHom.hom with hψ₂def
    set σw := (S.hom.stalkMap w.underlying).hom with hσdef
    set θw := (AlgebraicGeometry.Scheme.stalkClosedPointTo (w.left ≫ S.hom)).hom with hθdef
    have hsurj : ∀ ψ : S.left.presheaf.stalk w.underlying →+* ℂ,
        ψ.comp σw = θw → Function.Surjective ψ := by
      intro ψ hψ
      have hsurjθ : Function.Surjective (ψ.comp σw) := by
        rw [hψ]
        exact hθw.2
      exact Function.Surjective.of_comp hsurjθ
    have hker : RingHom.ker ψ₁ = IsLocalRing.maximalIdeal
        (S.left.presheaf.stalk w.underlying) :=
      IsLocalRing.ker_eq_maximalIdeal ψ₁ (hsurj ψ₁ hcastcomp)
    have hker2 : RingHom.ker ψ₂ = IsLocalRing.maximalIdeal
        (S.left.presheaf.stalk w.underlying) :=
      IsLocalRing.ker_eq_maximalIdeal ψ₂ (hsurj ψ₂ (hcomp w))
    set ψq₁ := Ideal.Quotient.lift _ ψ₁ (le_of_eq hker.symm) with hψq₁def
    set ψq₂ := Ideal.Quotient.lift _ ψ₂ (le_of_eq hker2.symm) with hψq₂def
    have hinj1 : Function.Injective ψq₁ :=
      RingHom.lift_injective_of_ker_le_ideal _
        (fun a ha => le_of_eq hker.symm ha) (le_of_eq hker)
    have hret : ∀ ψ : S.left.presheaf.stalk w.underlying →+* ℂ, ψ.comp σw = θw →
        ψ.comp (σw.comp (RingEquiv.ofBijective θw hθw).symm.toRingHom) = RingHom.id ℂ := by
      intro ψ hψ
      ext c
      show (ψ.comp σw) ((RingEquiv.ofBijective θw hθw).symm c) = c
      rw [hψ]
      exact (RingEquiv.ofBijective θw hθw).apply_symm_apply c
    letI : Algebra ℂ (S.left.presheaf.stalk w.underlying) :=
      (σw.comp (RingEquiv.ofBijective θw hθw).symm.toRingHom).toAlgebra
    have hψq₁ : ∀ c : ℂ, ψq₁ (algebraMap ℂ _ c) = c := by
      intro c
      exact congrFun (congrArg DFunLike.coe (hret ψ₁ hcastcomp)) c
    have hψq₂ : ∀ c : ℂ, ψq₂ (algebraMap ℂ _ c) = c := by
      intro c
      exact congrFun (congrArg DFunLike.coe (hret ψ₂ (hcomp w))) c
    have halg1 : ∀ t, algebraMap ℂ _ (ψq₁ t) = t := by
      intro t
      apply hinj1
      exact hψq₁ (ψq₁ t)
    ext t
    have e1 : ψq₁ (Ideal.Quotient.mk _ t) = ψ₂ t := by
      have h := congrArg ψq₂ (halg1 (Ideal.Quotient.mk _ t))
      rw [hψq₂] at h
      exact h
    rw [← e1]
    rfl
  have hcastmorphism : (cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) h)
      z.stalkHom) = w.stalkHom := by
    have hheqhom : HEq z.stalkHom.hom w.stalkHom.hom :=
      (cast_heq _ _).symm.trans (heq_of_eq huniq)
    have hheq : HEq z.stalkHom w.stalkHom := by
      rw [← CommRingCat.ofHom_hom z.stalkHom, ← CommRingCat.ofHom_hom w.stalkHom]
      congr 1
      · exact congrArg (fun o : CommRingCat => ↥o) (congrArg (S.left.presheaf.stalk) h)
      · congr
    exact cast_eq_iff_heq.mpr hheq
  have hsd : z.stalkData = w.stalkData := by
    refine Sigma.ext h ((cast_heq (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) h) z.stalkData.2).symm.trans (heq_of_eq ?_))
    apply Subtype.ext
    have hval : (cast (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) h)
        z.stalkData.2).1 =
        cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) h) z.stalkData.2.1 := by
      exact @Eq.rec (↥S.left) z.underlying
        (fun y (hy : z.underlying = y) =>
          (cast (congrArg (fun x => {f : S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ //
            IsLocalHom f.hom}) hy) z.stalkData.2).1 =
          cast (congrArg (fun x => S.left.presheaf.stalk x ⟶ CommRingCat.of ℂ) hy)
            z.stalkData.2.1) rfl w.underlying h
    rw [hval]
    exact hcastmorphism
  have hleft : z.left = w.left := (AlgebraicGeometry.SpecToEquivOfLocalRing S.left (CommRingCat.of ℂ)).injective hsd
  exact Over.OverMorphism.ext hleft

/-- The fibre of an étale map on complex points is finite: it injects into the finite
scheme-theoretic fibre. -/
private lemma finite_fiber_pointMap {S' S : Over B} (a : S' ⟶ S) (ha : Etale a.left)
    (hqc' : CompactSpace S'.left) (hqs : QuasiSeparatedSpace S.left)
    [AlgebraicGeometry.LocallyOfFiniteType S'.hom] [AlgebraicGeometry.LocallyOfFiniteType S.hom] (y : Point ℂ S') :
    {z : Point ℂ S' | Point.map a z = Point.map a y}.Finite := by
  haveI := ha
  haveI := hqc'
  haveI := hqs
  haveI : QuasiCompact a.left := AlgebraicGeometry.quasiCompact_of_compactSpace _
  have hfin : (a.left.base ⁻¹' {(Point.map a y).underlying}).Finite :=
    a.left.finite_preimage_singleton _
  haveI : Finite ↥(a.left.base ⁻¹' {(Point.map a y).underlying}) :=
    Set.finite_coe_iff.mpr hfin
  have hfin' : Finite ↥{z : Point ℂ S' | Point.map a z = Point.map a y} := by
    apply Finite.of_injective (f := fun z : ↥{z : Point ℂ S' | Point.map a z = Point.map a y} =>
      (⟨z.1.underlying, by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        have h1 : (Point.map a z.1).underlying = (Point.map a y).underlying := congrArg _ z.2
        rwa [Point.underlying_map, Point.underlying_map] at h1⟩ :
        ↥(a.left.base ⁻¹' {(Point.map a y).underlying})))
    intro z w hzw
    exact Subtype.ext (point_eq_of_underlying_eq (congrArg Subtype.val hzw))
  exact Set.finite_coe_iff.mp hfin'

/-- An étale morphism of complex schemes induces a local homeomorphism on complex
points. -/
theorem isLocalHomeomorph_pointMap_of_etale {S' S : Over B} (a : S' ⟶ S) (ha : Etale a.left)
    (hqc' : CompactSpace S'.left) (hqs : QuasiSeparatedSpace S.left)
    [AlgebraicGeometry.LocallyOfFiniteType S'.hom] [AlgebraicGeometry.LocallyOfFiniteType S.hom] :
    IsLocalHomeomorph (Point.map a) := by
  haveI := ha
  haveI := hqc'
  haveI := hqs
  classical
  apply IsLocalHomeomorph.mk
  intro y
  obtain ⟨U, V, hUopen, hVopen, hyU, hyV, e, he1, he2⟩ :=
    ehresmannFibration_localProductChart a y
  have hmap : ∀ z : Point ℂ S', (Point.continuousMap a) z = Point.map a z := fun z => rfl
  -- The fibre point singled out by the chart at `y`, and its isolation in the fibre.
  set yF : {z : Point ℂ S' // z ∈ V ∧ (Point.continuousMap a) z = (Point.continuousMap a) y} :=
    (e ⟨y, hyV, hyU⟩).2 with hyFdef
  have hyFopen : IsOpen ({yF} : Set {z : Point ℂ S' // z ∈ V ∧
      (Point.continuousMap a) z = (Point.continuousMap a) y}) := by
    have hdisc := a.left.isDiscrete_preimage_singleton (Point.map a y).underlying
    haveI : DiscreteTopology ↥(a.left.base ⁻¹' {(Point.map a y).underlying}) :=
      hdisc.to_subtype
    obtain ⟨W', hW'open, hW'eq⟩ := isOpen_induced_iff.mp
      (isOpen_discrete ({⟨yF.1.underlying, by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact congrArg Point.underlying yF.2.2⟩} :
        Set ↥(a.left.base ⁻¹' {(Point.map a y).underlying})))
    have heq : ({yF} : Set {z : Point ℂ S' // z ∈ V ∧
        (Point.continuousMap a) z = (Point.continuousMap a) y}) =
        Subtype.val ⁻¹' (Point.overOpen (⟨W', hW'open⟩ : S'.left.Opens)) := by
      ext ⟨z, hzV, hzz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, AlgebraicGeometry.Point.overOpen, Set.mem_setOf_eq]
      constructor
      · intro h
        have hz1 : z = yF.1 := congrArg Subtype.val h
        rw [hz1]
        have hmem : (⟨yF.1.underlying, by
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact congrArg Point.underlying yF.2.2⟩ :
            ↥(a.left.base ⁻¹' {(Point.map a y).underlying})) ∈
            Subtype.val ⁻¹' W' := by
          rw [hW'eq]
          rfl
        exact hmem
      · intro hzW'
        have hzfib : z.underlying ∈ a.left.base ⁻¹' {(Point.map a y).underlying} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact congrArg Point.underlying hzz
        have hzeq : z.underlying = yF.1.underlying := by
          have hmem : (⟨z.underlying, hzfib⟩ :
              ↥(a.left.base ⁻¹' {(Point.map a y).underlying})) ∈ Subtype.val ⁻¹' W' := hzW'
          rw [hW'eq] at hmem
          exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
        exact Subtype.ext (point_eq_of_underlying_eq hzeq)
    rw [heq]
    exact (AlgebraicGeometry.Point.isOpen_overOpen _).preimage continuous_subtypeVal
  -- The chart slice over `U` at the fibre point `yF`, as a subset of the ambient space.
  set W : Set (Point ℂ S') := Subtype.val '' (e.symm '' (Set.univ ×ˢ {yF})) with hWdef
  have hEopen : IsOpen {z : Point ℂ S' | z ∈ V ∧ Point.map a z ∈ U} :=
    hVopen.inter (hUopen.preimage (Point.continuous_map a))
  have hWopen : IsOpen W :=
    hEopen.isOpenEmbedding_subtypeVal.isOpenMap _
      (e.symm.isOpenMap _ (isOpen_univ.prod hyFopen))
  have hyW : y ∈ W := by
    have h1 : e ⟨y, hyV, hyU⟩ = (⟨Point.map a y, hyU⟩, yF) := by
      apply Prod.ext
      · exact Subtype.ext (he1 _)
      · rfl
    have h2 : e.symm (⟨Point.map a y, hyU⟩, yF) = ⟨y, hyV, hyU⟩ := by
      rw [← h1]
      exact e.symm_apply_apply _
    exact ⟨e.symm (⟨Point.map a y, hyU⟩, yF), ⟨(⟨Point.map a y, hyU⟩, yF),
      ⟨Set.mem_univ _, rfl⟩, rfl⟩, by rw [h2]⟩
  -- The inverse map of the chart slice.
  let g : Point ℂ S → Point ℂ S' := fun s =>
    if hs : s ∈ U then (e.symm (⟨s, hs⟩, yF)).1 else y
  have hgcont : ContinuousOn g U := by
    have hcont : Continuous (fun s : ↥U => (e.symm (s, yF)).1) :=
      continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
    rw [continuousOn_iff_continuous_restrict]
    exact hcont.congr (fun s => by
      show (e.symm (s, yF)).1 =
        (if hs : s.1 ∈ U then (e.symm (⟨s.1, hs⟩, yF)).1 else y)
      rw [dif_pos s.2])
  have hleft : Set.LeftInvOn g (Point.map a) (W ∩ (Point.map a) ⁻¹' U) := by
    rintro x ⟨hxW, hxU⟩
    obtain ⟨w, hwU, rfl⟩ := hxW
    obtain ⟨p, hp, rfl⟩ := hwU
    obtain ⟨s, sf⟩ := p
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hp
    subst hp
    have hmapx : Point.map a (e.symm (s, yF)).1 = s.1 := he2 s yF
    show g (Point.map a (e.symm (s, yF)).1) = (e.symm (s, yF)).1
    rw [hmapx]
    simp only [g, dif_pos s.2]
  have hright : Set.RightInvOn g (Point.map a) (U ∩ g ⁻¹' W) := by
    rintro s ⟨hsU, -⟩
    show Point.map a (g s) = s
    simp only [g, dif_pos hsU]
    exact he2 ⟨s, hsU⟩ yF
  refine ⟨(Point.continuous_map a).continuousOn.toOpenPartialHomeomorph hgcont
    hWopen hUopen hleft hright, ?_, fun x _ => by simp⟩
  rw [ContinuousOn.toOpenPartialHomeomorph_source]
  exact ⟨hyW, hyU⟩
end HodgeAtoms
