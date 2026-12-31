module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.common_chart_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.is_toric_morphism_of_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.pullback_twist
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.Algebra.MonoidAlgebra.KrullDimension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Near a closed point of the common target, two toroidal morphisms are base changes of toric
morphisms along one and the same étale chart. -/
theorem exists_common_toroidal_chart {W1 W2 Y : Over 𝐒}
    [IsIntegral W1.left] [IsProper W1.hom] [IsIntegral W2.left] [IsProper W2.hom]
    [IsIntegral Y.left] [IsProper Y.hom]
    {U1 : W1.left.Opens} {U2 : W2.left.Opens} {UY : Y.left.Opens}
    (g1 : W1 ⟶ Y) (g2 : W2 ⟶ Y)
    (h1 : IsToroidalMorphism U1 UY g1) (h2 : IsToroidalMorphism U2 UY g2)
    (q : Y.left) (hq : IsClosed ({q} : Set Y.left)) :
    ∃ (V : Y.left.Opens) (_ : q ∈ V) (X0 X1 X2 : ToricVariety)
      (t1 : X1.X ⟶ X0.X) (t2 : X2.X ⟶ X0.X)
      (b1 : TauCeti.SplitTorus.groupScheme ℂ (Fin X1.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X0.rank))
      (b2 : TauCeti.SplitTorus.groupScheme ℂ (Fin X2.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X0.rank))
      (κ : V.toScheme ⟶ X0.X.left)
      (a1 : (g1.left ⁻¹ᵁ V).toScheme ⟶ X1.X.left)
      (a2 : (g2.left ⁻¹ᵁ V).toScheme ⟶ X2.X.left),
      Etale κ ∧ κ ≫ X0.X.hom = V.ι ≫ Y.hom ∧
      a1 ≫ X1.X.hom = (g1.left ⁻¹ᵁ V).ι ≫ W1.hom ∧
      a2 ≫ X2.X.hom = (g2.left ⁻¹ᵁ V).ι ≫ W2.hom ∧
      X1.embedding ≫ t1 = (Grp.forget (Over 𝐒)).map b1.hom ≫ X0.embedding ∧
      X2.embedding ≫ t2 = (Grp.forget (Over 𝐒)).map b2.hom ≫ X0.embedding ∧
      IsPullback a1 (g1.left ∣_ V) t1.left κ ∧
      IsPullback a2 (g2.left ∣_ V) t2.left κ ∧
      (∀ v : V.toScheme, v.1 ∈ UY ↔ κ v ∈ Set.range X0.embedding.left) ∧
      (∀ w : (g1.left ⁻¹ᵁ V).toScheme, w.1 ∈ U1 ↔ g1.left w.1 ∈ UY) ∧
      (∀ w : (g2.left ⁻¹ᵁ V).toScheme, w.1 ∈ U2 ↔ g2.left w.1 ∈ UY) := by
  classical
  obtain ⟨n, S1, V1, hq1, Z1, X1, φ1, t1, b1, κ1, a1, hfg1, hsat1, hgen1, hφ1, htor1, hκ1,
    hκ1b, ha1b, hsq1, hpb1, hUY1, hU1, hcen1⟩ := exists_toroidal_morphism_chart g1 h1 q hq
  obtain ⟨n2, S2, V2, hq2, Z2, X2, φ2, t2, b2, κ2, a2, hfg2, hsat2, hgen2, hφ2, htor2, hκ2,
    hκ2b, ha2b, hsq2, hpb2, hUY2, hU2, hcen2⟩ := exists_toroidal_morphism_chart g2 h2 q hq
  have := Z1.integral
  have := Z2.integral
  have := Z1.locallyOfFiniteType
  have := hκ1
  have := hκ2
  -- The two charts on the intersection.
  let V12 : Y.left.Opens := V1 ⊓ V2
  have hq12 : q ∈ V12 := ⟨hq1, hq2⟩
  let q12 : V12.toScheme := ⟨q, hq12⟩
  have hq12cl : IsClosed ({q12} : Set V12.toScheme) := by
    have h : ({q12} : Set V12.toScheme) = V12.ι ⁻¹' {q} := by
      ext x
      exact ⟨fun hx => by rw [Set.mem_singleton_iff] at hx; subst hx; rfl,
        fun hx => Subtype.ext hx⟩
    rw [h]
    exact hq.preimage V12.ι.continuous
  have : Nonempty V12.toScheme := ⟨q12⟩
  have : IsIntegral V12.toScheme := isIntegral_of_isOpenImmersion V12.ι
  let fC : V12.toScheme ⟶ 𝐒 := V12.ι ≫ Y.hom
  have : LocallyOfFiniteType fC := inferInstanceAs (LocallyOfFiniteType (V12.ι ≫ Y.hom))
  let r1 : V12.toScheme ⟶ V1.toScheme := Y.left.homOfLE inf_le_left
  let r2 : V12.toScheme ⟶ V2.toScheme := Y.left.homOfLE inf_le_right
  have hr1 : r1 ≫ V1.ι = V12.ι := Scheme.homOfLE_ι _ _
  have hr2 : r2 ≫ V2.ι = V12.ι := Scheme.homOfLE_ι _ _
  have hr1q : r1 q12 = ⟨q, hq1⟩ := Subtype.ext (congrArg (fun m => m q12) hr1)
  have hr2q : r2 q12 = ⟨q, hq2⟩ := Subtype.ext (congrArg (fun m => m q12) hr2)
  let e1 : V12.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S1)) := r1 ≫ κ1 ≫ φ1.hom
  let e2 : V12.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S2)) := r2 ≫ κ2 ≫ φ2.hom
  have he1 : Etale e1 := inferInstanceAs (Etale (r1 ≫ κ1 ≫ φ1.hom))
  have he2 : Etale e2 := inferInstanceAs (Etale (r2 ≫ κ2 ≫ φ2.hom))
  have he1base : e1 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S1))) =
      fC := by
    change (r1 ≫ κ1 ≫ φ1.hom) ≫ _ = V12.ι ≫ Y.hom
    rw [Category.assoc, Category.assoc, hφ1, hκ1b, ← Category.assoc, hr1]
  have he2base : e2 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S2))) =
      fC := by
    change (r2 ≫ κ2 ≫ φ2.hom) ≫ _ = V12.ι ≫ Y.hom
    rw [Category.assoc, Category.assoc, hφ2, hκ2b, ← Category.assoc, hr2]
  -- The two lattices have the same rank.
  have hrank : ∀ {m : ℕ} (S : AddSubmonoid (Fin m → ℤ)), S.FG →
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) →
      ∀ (Z : ToricVariety) (φ : Z.X.left ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
        (e : V12.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) [Etale e],
        e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = fC →
        ringKrullDim (V12.toScheme.presheaf.stalk q12) = (m : ℕ) := by
    intro m S hfg hgen Z φ e _ hebase
    have := Z.integral
    have : IsIntegral (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) := by
      have : Nonempty (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) := ⟨e q12⟩
      exact isIntegral_of_isOpenImmersion φ.inv
    have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ S) := by
      have : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hfg
      infer_instance
    let s : Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)) ⟶ 𝐒 :=
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S)))
    have : LocallyOfFiniteType s := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr ‹_›
    have hcl : IsClosed ({e q12} : Set (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))) :=
      Stacks.AlgebraicGeometry.isClosed_singleton_image_of_locallyOfFiniteType ℂ e fC s hebase
        q12 hq12cl
    have h1 := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_stalk_of_isIntegral
      ℂ _ s (e q12) hcl
    have h2 := Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale e q12
    have htop : AddSubgroup.closure (S : Set (Fin m → ℤ)) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := hgen x
      exact sub_mem (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
    have h3 : ringKrullDim (AddMonoidAlgebra ℂ S) = (m : ℕ) := by
      rw [AddSubmonoid.FG.ringKrullDim_addMonoidAlgebra hfg, htop]
      have h4 : Module.finrank ℤ (⊤ : AddSubgroup (Fin m → ℤ)) = m :=
        (AddEquiv.toIntLinearEquiv (AddSubgroup.topEquiv (G := Fin m → ℤ))).finrank_eq.trans
          (Module.finrank_fin_fun ℤ)
      rw [h4]
    rw [h2, ← h1]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (AddMonoidAlgebra ℂ S)).trans h3
  have hn : n = n2 := by
    have h1' := hrank S1 hfg1 hgen1 Z1 φ1 e1 he1base
    have h2' := hrank S2 hfg2 hgen2 Z2 φ2 e2 he2base
    exact_mod_cast h1'.symm.trans h2'
  subst hn
  -- Both charts have the same centre and the same boundary.
  have hgerm : ∀ {R : CommRingCat} (e : V12.toScheme ⟶ Spec R) (z : V12.toScheme) (r : R),
      IsUnit ((V12.toScheme.presheaf.germ ⊤ z trivial).hom
        (((Scheme.ΓSpecIso R).inv ≫ e.appTop).hom r)) ↔ r ∉ (e z).asIdeal := by
    intro R e z r
    rw [← Scheme.mem_basicOpen V12.toScheme _ z trivial]
    have h1 : V12.toScheme.basicOpen (((Scheme.ΓSpecIso R).inv ≫ e.appTop).hom r) =
        e ⁻¹ᵁ PrimeSpectrum.basicOpen r :=
      (Scheme.preimage_basicOpen_top e _).symm.trans
        (congrArg (e ⁻¹ᵁ ·) (basicOpen_eq_of_affine (R := R) r))
    rw [h1]
    rfl
  have hc1 : ∀ x (hx : x ∈ S1), (¬ IsUnit ((V12.toScheme.presheaf.germ ⊤ q12 trivial).hom
      (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S1))).inv ≫
        e1.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S1 := by
    intro x hx
    have h : e1 q12 = φ1.hom (κ1 ⟨q, hq1⟩) := congrArg (fun z => φ1.hom (κ1 z)) hr1q
    refine (not_congr (hgerm e1 q12 _)).trans (not_not.trans ?_)
    rw [h]
    exact hcen1 ⟨x, hx⟩
  have hc2 : ∀ x (hx : x ∈ S2), (¬ IsUnit ((V12.toScheme.presheaf.germ ⊤ q12 trivial).hom
      (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S2))).inv ≫
        e2.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S2 := by
    intro x hx
    have h : e2 q12 = φ2.hom (κ2 ⟨q, hq2⟩) := congrArg (fun z => φ2.hom (κ2 z)) hr2q
    refine (not_congr (hgerm e2 q12 _)).trans (not_not.trans ?_)
    rw [h]
    exact hcen2 ⟨x, hx⟩
  have hr1v : ∀ v : V12.toScheme, (r1 v).1 = v.1 := fun v => congrArg (fun m => m v) hr1
  have hr2v : ∀ v : V12.toScheme, (r2 v).1 = v.1 := fun v => congrArg (fun m => m v) hr2
  have hb1 : ∀ v : V12.toScheme, v.1 ∈ UY ↔ ∀ x (hx : x ∈ S1),
      IsUnit ((V12.toScheme.presheaf.germ ⊤ v trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S1))).inv ≫
          e1.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))) := by
    intro v
    rw [← hr1v v, hUY1, htor1]
    exact ⟨fun h x hx => (hgerm e1 v _).mpr (h ⟨x, hx⟩),
      fun h x => (hgerm e1 v _).mp (h x.1 x.2)⟩
  have hb2 : ∀ v : V12.toScheme, v.1 ∈ UY ↔ ∀ x (hx : x ∈ S2),
      IsUnit ((V12.toScheme.presheaf.germ ⊤ v trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S2))).inv ≫
          e2.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))) := by
    intro v
    rw [← hr2v v, hUY2, htor2]
    exact ⟨fun h x hx => (hgerm e2 v _).mpr (h ⟨x, hx⟩),
      fun h x => (hgerm e2 v _).mp (h x.1 x.2)⟩
  have hIC : IsIntegrallyClosed (V12.toScheme.presheaf.stalk q12) := by
    have : Etale (r1 ≫ κ1) := inferInstance
    exact ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale (r1 ≫ κ1) q12).mp
      ⟨inferInstance, Z1.normal_local_ring _⟩).2
  obtain ⟨m1, l1, sf1, xx1, hS1, hsf1, hsf01, hsfp1, hxx1⟩ :=
    exists_facet_data S1 hfg1 hsat1 hgen1
  obtain ⟨m2, l2, sf2, xx2, hS2, hsf2, hsf02, hsfp2, hxx2⟩ :=
    exists_facet_data S2 hfg2 hsat2 hgen2
  obtain ⟨V', hqV', th, hth, u, hu⟩ := exists_open_addEquiv_and_unitHom_of_two_charts
    fC q12 hIC e1 e2 hS1 hsf1 hsf01 hsfp1 hxx1 hS2 hsf2 hsf02 hsfp2 hxx2 hc1 hc2
    (fun v => (hb1 v).symm.trans (hb2 v))
  -- Pass to an affine neighbourhood.
  obtain ⟨V, hVaff, hqV, hVle⟩ : ∃ V : Y.left.Opens, IsAffineOpen V ∧ q ∈ V ∧
      V ≤ V12.ι ''ᵁ V' := by
    obtain ⟨V, hV, hqV, hle⟩ := exists_isAffineOpen_mem_and_subset
      (show q ∈ V12.ι ''ᵁ V' from ⟨q12, hqV', rfl⟩)
    exact ⟨V, hV, hqV, hle⟩
  have hV12 : V ≤ V12 := hVle.trans (V12.ι_image_le V')
  have : IsAffine V.toScheme := hVaff
  let mu0 : V.toScheme ⟶ V12.toScheme := Y.left.homOfLE hV12
  have hmu0 : mu0 ≫ V12.ι = V.ι := Scheme.homOfLE_ι _ _
  have hmu0V' : ∀ z : V.toScheme, mu0 z ∈ V' := by
    intro z
    obtain ⟨y, hy, hyz⟩ := hVle z.2
    have h : mu0 z = y := V12.ι.isOpenEmbedding.injective
      ((congrArg (fun m => m z) hmu0).trans hyz.symm)
    rw [h]
    exact hy
  let B := Γ(V.toScheme, ⊤)
  let σ : V.toScheme ≅ Spec B := V.toScheme.isoSpec
  let strB : CommRingCat.of ℂ ⟶ B := Spec.preimage (σ.inv ≫ V.ι ≫ Y.hom)
  have hstrB : Spec.map strB = σ.inv ≫ V.ι ≫ Y.hom := Spec.map_preimage _
  let instB : Algebra ℂ B := strB.hom.toAlgebra
  let mu : Spec B ⟶ V12.toScheme := σ.inv ≫ mu0
  have hmubase : mu ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    change (σ.inv ≫ mu0) ≫ V12.ι ≫ Y.hom = Spec.map strB
    rw [hstrB, Category.assoc, ← Category.assoc mu0, hmu0]
  have hchart : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (e : V12.toScheme ⟶ Spec (CommRingCat.of R)),
      e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = fC →
      ∃ k : R →ₐ[ℂ] B, mu ≫ e = Spec.map (CommRingCat.ofHom k.toRingHom) := by
    intro R _ _ e he
    let k := Spec.preimage (mu ≫ e)
    have hk : Spec.map k = mu ≫ e := Spec.map_preimage _
    have hcomp : CommRingCat.ofHom (algebraMap ℂ R) ≫ k =
        CommRingCat.ofHom (algebraMap ℂ B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk]
      exact (Category.assoc _ _ _).trans ((congrArg (mu ≫ ·) he).trans hmubase)
    exact ⟨{ toRingHom := k.hom, commutes' := fun a => ConcreteCategory.congr_hom hcomp a },
      hk.symm⟩
  obtain ⟨k1, hk1⟩ := hchart e1 he1base
  obtain ⟨k2, hk2⟩ := hchart e2 he2base
  have hV'top : (⊤ : (Spec B).Opens) ≤ mu ⁻¹ᵁ V' := fun z _ => hmu0V' (σ.inv z)
  let ρ : Γ(V12.toScheme, V') →+* B :=
    (mu.appLE V' ⊤ hV'top ≫ (Scheme.ΓSpecIso B).hom).hom
  have hρ : ∀ {R : CommRingCat} (e : V12.toScheme ⟶ Spec R) (k : R ⟶ B),
      mu ≫ e = Spec.map k → ∀ r : R,
      ρ ((V12.toScheme.presheaf.map (homOfLE le_top).op).hom
        (((Scheme.ΓSpecIso R).inv ≫ e.appTop).hom r)) = k.hom r := by
    intro R e k hk r
    have h : (Scheme.ΓSpecIso R).inv ≫ e.appTop ≫
        V12.toScheme.presheaf.map (homOfLE le_top).op ≫ mu.appLE V' ⊤ hV'top ≫
          (Scheme.ΓSpecIso B).hom = k := by
      have h1 : V12.toScheme.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op ≫
          mu.appLE V' ⊤ hV'top = mu.appTop := by
        rw [Scheme.Hom.map_appLE]
        exact (congrArg (mu.app ⊤ ≫ ·) ((Spec B).presheaf.map_id _)).trans (Category.comp_id _)
      rw [← Category.assoc (V12.toScheme.presheaf.map _), h1,
        ← Category.assoc e.appTop, ← Scheme.Hom.comp_appTop, hk, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun m => m.hom r) h
  let u' : Multiplicative (Fin n → ℤ) →* Bˣ := (Units.map ρ.toMonoidHom).comp u
  have hrel : ∀ y (hy : y ∈ S2), k2 (AddMonoidAlgebra.single ⟨y, hy⟩ 1) =
      (u' (Multiplicative.ofAdd y) : B) *
        k1 (AddMonoidAlgebra.single ⟨th y, (hth y).mp hy⟩ 1) := by
    intro y hy
    have h := congrArg ρ (hu y hy)
    rw [map_mul, hρ e2 (CommRingCat.ofHom k2.toRingHom) hk2,
      hρ e1 (CommRingCat.ofHom k1.toRingHom) hk1] at h
    exact h
  -- Torus coordinates on the two toric charts.
  have hT : ∀ {S : AddSubmonoid (Fin n → ℤ)} (Z : ToricVariety)
      (φ : Z.X.left ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))),
      (∀ p : Z.X.left, p ∈ Set.range Z.embedding.left ↔
        ∀ x : S, AddMonoidAlgebra.single x (1 : ℂ) ∉ (φ.hom p).asIdeal) →
      ∀ p ∈ Set.range Z.embedding.left, ∀ x : S,
        AddMonoidAlgebra.single x (1 : ℂ) ∉ (φ.hom p).asIdeal :=
    fun Z φ h p hp => (h p).mp hp
  obtain ⟨α1, c1, hco1⟩ := exists_torus_chart_coordinates Z1 S1 hgen1 φ1 hφ1 (hT Z1 φ1 htor1)
  obtain ⟨α2, c2, hco2⟩ := exists_torus_chart_coordinates Z2 S2 hgen2 φ2 hφ2 (hT Z2 φ2 htor2)
  -- The toric isomorphism between the two charts.
  let thm : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ℤ) :=
    AddMonoidHom.toMultiplicative th.toAddMonoidHom
  let Λ : Multiplicative (Fin n → ℤ) →* ℂˣ := c2 / c1.comp thm
  have hΛ : ∀ y : Fin n → ℤ, (Λ (Multiplicative.ofAdd y) : ℂ) *
      (c1 (Multiplicative.ofAdd (th y)) : ℂ) = (c2 (Multiplicative.ofAdd y) : ℂ) := by
    intro y
    have h : Λ (Multiplicative.ofAdd y) * c1 (Multiplicative.ofAdd (th y)) =
        c2 (Multiplicative.ofAdd y) := by
      change c2 (Multiplicative.ofAdd y) / c1 (Multiplicative.ofAdd (th y)) *
        c1 (Multiplicative.ofAdd (th y)) = _
      exact div_mul_cancel _ _
    exact congrArg Units.val h
  have hth' : ∀ x, x ∈ S1 ↔ th.symm x ∈ S2 := fun x => by
    rw [hth, AddEquiv.apply_symm_apply]
  let R12 : AddMonoidAlgebra ℂ S2 →ₐ[ℂ] AddMonoidAlgebra ℂ S1 :=
    AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ S1) S2
      { toFun := fun y => AddMonoidAlgebra.single
          ⟨th y.toAdd.1, (hth _).mp y.toAdd.2⟩ (Λ (Multiplicative.ofAdd y.toAdd.1) : ℂ)
        map_one' := by
          rw [AddMonoidAlgebra.one_def]
          congr 1
          · exact Subtype.ext (map_zero th)
          · exact congrArg Units.val (map_one Λ)
        map_mul' := fun y z => by
          rw [AddMonoidAlgebra.single_mul_single]
          congr 1
          · exact Subtype.ext (map_add th _ _)
          · exact congrArg Units.val
              (map_mul Λ (Multiplicative.ofAdd y.toAdd.1) (Multiplicative.ofAdd z.toAdd.1)) }
  let R21 : AddMonoidAlgebra ℂ S1 →ₐ[ℂ] AddMonoidAlgebra ℂ S2 :=
    AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ S2) S1
      { toFun := fun x => AddMonoidAlgebra.single
          ⟨th.symm x.toAdd.1, (hth' _).mp x.toAdd.2⟩
          ((Λ (Multiplicative.ofAdd (th.symm x.toAdd.1)))⁻¹ : ℂˣ)
        map_one' := by
          rw [AddMonoidAlgebra.one_def]
          congr 1
          · exact Subtype.ext (map_zero th.symm)
          · change ((Λ (Multiplicative.ofAdd (th.symm 0)))⁻¹ : ℂˣ).val = 1
            rw [map_zero, ofAdd_zero, map_one, inv_one, Units.val_one]
        map_mul' := fun x z => by
          rw [AddMonoidAlgebra.single_mul_single]
          congr 1
          · exact Subtype.ext (map_add th.symm _ _)
          · change ((Λ (Multiplicative.ofAdd (th.symm (x.toAdd.1 + z.toAdd.1))))⁻¹ : ℂˣ).val = _
            rw [map_add, ofAdd_add, map_mul, mul_inv, Units.val_mul] }
  have hR12 : ∀ (y : Fin n → ℤ) (hy : y ∈ S2) (d : ℂ),
      R12 (AddMonoidAlgebra.single ⟨y, hy⟩ d) =
        AddMonoidAlgebra.single ⟨th y, (hth y).mp hy⟩
          (d * (Λ (Multiplicative.ofAdd y) : ℂ)) := by
    intro y hy d
    simp only [R12, AddMonoidAlgebra.lift_single]
    change d • AddMonoidAlgebra.single _ _ = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
    rfl
  have hR21 : ∀ (x : Fin n → ℤ) (hx : x ∈ S1) (d : ℂ),
      R21 (AddMonoidAlgebra.single ⟨x, hx⟩ d) =
        AddMonoidAlgebra.single ⟨th.symm x, (hth' x).mp hx⟩
          (d * ((Λ (Multiplicative.ofAdd (th.symm x)))⁻¹ : ℂˣ)) := by
    intro x hx d
    simp only [R21, AddMonoidAlgebra.lift_single]
    change d • AddMonoidAlgebra.single _ _ = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
    rfl
  have hR1 : R12.comp R21 = AlgHom.id ℂ _ := by
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    change R12 (R21 (AddMonoidAlgebra.single ⟨x.1, x.2⟩ 1)) =
      AddMonoidAlgebra.single ⟨x.1, x.2⟩ 1
    rw [hR21, hR12]
    congr 1
    · exact Subtype.ext (th.apply_symm_apply _)
    · rw [one_mul, Units.inv_mul]
  have hR2 : R21.comp R12 = AlgHom.id ℂ _ := by
    refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
    change R21 (R12 (AddMonoidAlgebra.single ⟨y.1, y.2⟩ 1)) =
      AddMonoidAlgebra.single ⟨y.1, y.2⟩ 1
    rw [hR12, hR21]
    congr 1
    · exact Subtype.ext (th.symm_apply_apply _)
    · rw [one_mul, th.symm_apply_apply, Units.mul_inv]
  have hSpec : ∀ {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A']
      (f : A →ₐ[ℂ] A') (f' : A' →ₐ[ℂ] A), f.comp f' = AlgHom.id ℂ A' →
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom f'.toRingHom) =
        𝟙 _ := by
    intro A A' _ _ _ _ f f' h
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h' : f.toRingHom.comp f'.toRingHom = RingHom.id A' :=
      congrArg AlgHom.toRingHom h
    rw [h']
    exact Spec.map_id _
  have hRbase : ∀ {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A']
      (f : A →ₐ[ℂ] A'), Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A')) := by
    intro A A' _ _ _ _ f
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun m => Spec.map (CommRingCat.ofHom m)) (RingHom.ext f.commutes)
  let θl : Z1.X.left ≅ Z2.X.left :=
    { hom := φ1.hom ≫ Spec.map (CommRingCat.ofHom R12.toRingHom) ≫ φ2.inv
      inv := φ2.hom ≫ Spec.map (CommRingCat.ofHom R21.toRingHom) ≫ φ1.inv
      hom_inv_id := by
        rw [Category.assoc, Category.assoc, φ2.inv_hom_id_assoc,
          ← Category.assoc (Spec.map (CommRingCat.ofHom R12.toRingHom)), hSpec _ _ hR1,
          Category.id_comp, φ1.hom_inv_id]
      inv_hom_id := by
        rw [Category.assoc, Category.assoc, φ1.inv_hom_id_assoc,
          ← Category.assoc (Spec.map (CommRingCat.ofHom R21.toRingHom)), hSpec _ _ hR2,
          Category.id_comp, φ2.hom_inv_id] }
  have hθbase : θl.hom ≫ Z2.X.hom = Z1.X.hom := by
    change (φ1.hom ≫ Spec.map (CommRingCat.ofHom R12.toRingHom) ≫ φ2.inv) ≫ Z2.X.hom = _
    rw [← hφ2, Category.assoc, Category.assoc, φ2.inv_hom_id_assoc, hRbase, hφ1]
  let θ : Z1.X ≅ Z2.X := Over.isoMk θl hθbase
  -- The torus part of the isomorphism.
  let mm : Multiplicative (Fin Z2.rank →₀ ℤ) ≃* Multiplicative (Fin Z1.rank →₀ ℤ) :=
    AddEquiv.toMultiplicative (α2.symm.trans (th.trans α1))
  let mi : TauCeti.SplitTorus.characterGroup (Fin Z2.rank) ≅
      TauCeti.SplitTorus.characterGroup (Fin Z1.rank) :=
    ObjectProperty.isoMk _ mm.toCommGrpIso
  let gT : TauCeti.SplitTorus.groupScheme ℂ (Fin Z1.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin Z2.rank) :=
    { hom := groupSchemeMap ℂ mi.hom
      inv := groupSchemeMap ℂ mi.inv
      hom_inv_id := by
        rw [← groupSchemeMap_comp, mi.inv_hom_id, groupSchemeMap_id]
      inv_hom_id := by
        rw [← groupSchemeMap_comp, mi.hom_inv_id, groupSchemeMap_id] }
  have coords : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {S : AddSubmonoid (Fin n → ℤ)}
      (Z : ToricVariety) (φ : Z.X.left ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))),
      φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Z.X.hom →
      ∀ g : (Spec (CommRingCat.of A)).asOver 𝐒 ⟶ Z.X,
      ∃ h : AddMonoidAlgebra ℂ S →ₐ[ℂ] A,
        g.left ≫ φ.hom = Spec.map (CommRingCat.ofHom h.toRingHom) := by
    intro A _ _ S Z φ hφ g
    let k := Spec.preimage (g.left ≫ φ.hom)
    have hk : Spec.map k = g.left ≫ φ.hom := Spec.map_preimage _
    have hcomp : CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S)) ≫ k =
        CommRingCat.ofHom (algebraMap ℂ A) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk]
      exact (Category.assoc _ _ _).trans ((congrArg (g.left ≫ ·) hφ).trans (Over.w g))
    exact ⟨{ toRingHom := k.hom, commutes' := fun a => ConcreteCategory.congr_hom hcomp a },
      hk.symm⟩
  have hθpt : ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      (g : (Spec (CommRingCat.of A)).asOver 𝐒 ⟶ Z1.X) (h : AddMonoidAlgebra ℂ S1 →ₐ[ℂ] A),
      g.left ≫ φ1.hom = Spec.map (CommRingCat.ofHom h.toRingHom) →
      (g ≫ θ.hom).left ≫ φ2.hom = Spec.map (CommRingCat.ofHom (h.comp R12).toRingHom) := by
    intro A _ _ g h hg
    change (g.left ≫ φ1.hom ≫ Spec.map (CommRingCat.ofHom R12.toRingHom) ≫ φ2.inv) ≫ φ2.hom = _
    rw [Category.assoc, Category.assoc, Category.assoc, φ2.inv_hom_id, Category.comp_id,
      ← Category.assoc, hg]
    exact (Spec.map_comp _ _).symm
  have uniq : ∀ {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A']
      (f f' : A →ₐ[ℂ] A'),
      Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom f'.toRingHom) →
      f = f' := by
    intro A A' _ _ _ _ f f' h
    exact AlgHom.ext fun a => ConcreteCategory.congr_hom (Spec.map_injective h) a
  have hθT : Z1.embedding ≫ θ.hom = (Grp.forget (Over 𝐒)).map gT.hom ≫ Z2.embedding := by
    let M1 := Multiplicative (Fin Z1.rank →₀ ℤ)
    let T1 := TauCeti.SplitTorus.groupScheme ℂ (Fin Z1.rank)
    let ut : (Spec (CommRingCat.of (MonoidAlgebra ℂ M1))).asOver 𝐒 ⟶ T1.X :=
      (groupSchemePointsMulEquiv (R := ℂ) (A := MonoidAlgebra ℂ M1)
        (TauCeti.SplitTorus.characterGroup (Fin Z1.rank))).symm
        (WithConv.toConv (AlgHom.id ℂ _))
    have hut : IsIso ut.left := by
      have h : ut.left = eqToHom (groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin Z1.rank))).symm := by
        rw [groupSchemePointsMulEquiv_symm_apply_left]
        change Spec.map (𝟙 (CommRingCat.of (MonoidAlgebra ℂ M1))) ≫ _ = _
        rw [Spec.map_id, Category.id_comp]
      rw [h]
      exact (eqToIso (groupScheme_X_left ℂ _).symm).isIso_hom
    have key : ut ≫ Z1.embedding ≫ θ.hom =
        ut ≫ (Grp.forget (Over 𝐒)).map gT.hom ≫ Z2.embedding := by
      obtain ⟨h, hh⟩ := coords Z1 φ1 hφ1 (ut ≫ Z1.embedding)
      obtain ⟨h', hh'⟩ := coords Z2 φ2 hφ2
        ((ut ≫ (Grp.forget (Over 𝐒)).map gT.hom) ≫ Z2.embedding)
      have heq : h.comp R12 = h' := by
        refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
        have e1' := (hco1 _ ut ⟨th y.1, (hth y.1).mp y.2⟩).1 h hh
        have e2' := (hco2 _ (ut ≫ (Grp.forget (Over 𝐒)).map gT.hom) y).1 h' hh'
        have hchi : schemePointsMulEquiv (R := ℂ)
            (TauCeti.SplitTorus.characterGroup (Fin Z2.rank))
            (ut ≫ (Grp.forget (Over 𝐒)).map gT.hom) (Multiplicative.ofAdd (α2 y.1)) =
            schemePointsMulEquiv (R := ℂ) (TauCeti.SplitTorus.characterGroup (Fin Z1.rank)) ut
              (Multiplicative.ofAdd (α1 (th y.1))) := by
          refine (DFunLike.congr_fun (schemePointsMulEquiv_groupSchemeMap mi.hom ut) _).trans ?_
          have hm : CommGrpCat.Hom.hom mi.hom.hom (Multiplicative.ofAdd (α2 y.1)) =
              Multiplicative.ofAdd (α1 (th y.1)) := by
            change Multiplicative.ofAdd (α1 (th (α2.symm (α2 y.1)))) = _
            rw [α2.symm_apply_apply]
          exact congrArg (fun z => schemePointsMulEquiv (R := ℂ)
            (TauCeti.SplitTorus.characterGroup (Fin Z1.rank)) ut z) hm
        change h (R12 (AddMonoidAlgebra.single ⟨y.1, y.2⟩ 1)) =
          h' (AddMonoidAlgebra.single ⟨y.1, y.2⟩ 1)
        rw [hR12, one_mul]
        have hs : AddMonoidAlgebra.single (⟨th y.1, (hth y.1).mp y.2⟩ : S1)
            (Λ (Multiplicative.ofAdd y.1) : ℂ) =
            (Λ (Multiplicative.ofAdd y.1) : ℂ) •
              AddMonoidAlgebra.single (⟨th y.1, (hth y.1).mp y.2⟩ : S1) 1 := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, Algebra.smul_def, e1', ← mul_assoc, ← map_mul, hΛ]
        exact (e2'.trans (by rw [hchi])).symm
      apply Over.OverMorphism.ext
      refine (cancel_mono φ2.hom).mp ?_
      have h1 := hθpt (ut ≫ Z1.embedding) h hh
      rw [heq] at h1
      exact h1.trans hh'.symm
    have : IsIso ut := by
      have : IsIso ((Over.forget 𝐒).map ut) := hut
      exact isIso_of_reflects_iso ut (Over.forget 𝐒)
    exact (cancel_epi ut).mp key
  -- The second chart is a torus translate of the first.
  let χw : Multiplicative (Fin Z2.rank →₀ ℤ) →* Bˣ :=
    (u' / (Units.map (algebraMap ℂ B).toMonoidHom).comp Λ).comp
      (AddMonoidHom.toMultiplicative α2.symm.toAddMonoidHom)
  let w : (Spec B).asOver 𝐒 ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin Z2.rank)).X :=
    (schemePointsMulEquiv (R := ℂ) (A := B)
      (TauCeti.SplitTorus.characterGroup (Fin Z2.rank))).symm χw
  have hw : ∀ y : Fin n → ℤ, (schemePointsMulEquiv (R := ℂ) (A := B)
      (TauCeti.SplitTorus.characterGroup (Fin Z2.rank)) w (Multiplicative.ofAdd (α2 y)) : B) *
      algebraMap ℂ B (Λ (Multiplicative.ofAdd y) : ℂ) = (u' (Multiplicative.ofAdd y) : B) := by
    intro y
    have h : χw (Multiplicative.ofAdd (α2 y)) *
        (Units.map (algebraMap ℂ B).toMonoidHom) (Λ (Multiplicative.ofAdd y)) =
        u' (Multiplicative.ofAdd y) := by
      have h1 : χw (Multiplicative.ofAdd (α2 y)) = u' (Multiplicative.ofAdd y) /
          (Units.map (algebraMap ℂ B).toMonoidHom) (Λ (Multiplicative.ofAdd y)) := by
        change u' (Multiplicative.ofAdd (α2.symm (α2 y))) /
          (Units.map (algebraMap ℂ B).toMonoidHom)
            (Λ (Multiplicative.ofAdd (α2.symm (α2 y)))) = _
        rw [α2.symm_apply_apply]
      rw [h1]
      exact div_mul_cancel _ _
    have h2 : schemePointsMulEquiv (R := ℂ) (A := B)
        (TauCeti.SplitTorus.characterGroup (Fin Z2.rank)) w = χw :=
      MulEquiv.apply_symm_apply _ _
    rw [h2]
    exact congrArg Units.val h
  let p1 : (Spec B).asOver 𝐒 ⟶ Z1.X :=
    Over.homMk (mu ≫ r1 ≫ κ1) (by
      change (mu ≫ r1 ≫ κ1) ≫ Z1.X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
      exact (Category.assoc _ _ _).trans ((congrArg (mu ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (r1 ≫ ·) hκ1b).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ Y.hom) hr1))))).trans hmubase))
  let p2 : (Spec B).asOver 𝐒 ⟶ Z2.X :=
    Over.homMk (mu ≫ r2 ≫ κ2) (by
      change (mu ≫ r2 ≫ κ2) ≫ Z2.X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
      exact (Category.assoc _ _ _).trans ((congrArg (mu ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (r2 ≫ ·) hκ2b).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ Y.hom) hr2))))).trans hmubase))
  let := Z2.action
  have hp : lift w (p1 ≫ θ.hom) ≫ Z2.action.smul = p2 := by
    have hp1 : p1.left ≫ φ1.hom = Spec.map (CommRingCat.ofHom k1.toRingHom) := by
      rw [← hk1]
      change (mu ≫ r1 ≫ κ1) ≫ φ1.hom = mu ≫ r1 ≫ κ1 ≫ φ1.hom
      simp only [Category.assoc]
    have hp2 : p2.left ≫ φ2.hom = Spec.map (CommRingCat.ofHom k2.toRingHom) := by
      rw [← hk2]
      change (mu ≫ r2 ≫ κ2) ≫ φ2.hom = mu ≫ r2 ≫ κ2 ≫ φ2.hom
      simp only [Category.assoc]
    have hpθ := @hθpt B _ instB p1 k1 hp1
    obtain ⟨h', hh'⟩ := @coords B _ instB S2 Z2 φ2 hφ2 (lift w (p1 ≫ θ.hom) ≫ Z2.action.smul)
    have heq : h' = k2 := by
      refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
      have e := (@hco2 B _ instB w y).2 (p1 ≫ θ.hom) (k1.comp R12) h' hpθ hh'
      rw [e, hrel y.1 y.2, AlgHom.comp_apply]
      change _ * k1 (R12 (AddMonoidAlgebra.single ⟨y.1, y.2⟩ 1)) = _
      rw [hR12, one_mul]
      have hs : AddMonoidAlgebra.single (⟨th y.1, (hth y.1).mp y.2⟩ : S1)
          (Λ (Multiplicative.ofAdd y.1) : ℂ) =
          (Λ (Multiplicative.ofAdd y.1) : ℂ) •
            AddMonoidAlgebra.single (⟨th y.1, (hth y.1).mp y.2⟩ : S1) 1 := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, Algebra.smul_def, ← mul_assoc, hw]
    apply Over.OverMorphism.ext
    refine (cancel_mono φ2.hom).mp ?_
    rw [heq] at hh'
    exact hh'.trans hp2.symm
  -- The second square, moved onto the first chart.
  have hle2 : V ≤ V2 := hV12.trans inf_le_right
  have hle1 : V ≤ V1 := hV12.trans inf_le_left
  have hrestrict : ∀ {W : Over 𝐒} (g : W ⟶ Y) {V0 : Y.left.Opens} (hle : V ≤ V0)
      {X X' : Scheme} (a : (g.left ⁻¹ᵁ V0).toScheme ⟶ X) (t : X ⟶ X') (κ : V0.toScheme ⟶ X'),
      IsPullback a (g.left ∣_ V0) t κ →
      IsPullback (W.left.homOfLE (show g.left ⁻¹ᵁ V ≤ g.left ⁻¹ᵁ V0 from
          fun _ hz => hle hz) ≫ a) (g.left ∣_ V) t (Y.left.homOfLE hle ≫ κ) := by
    intro W g V0 hle X X' a t κ h
    refine IsPullback.paste_horiz ?_ h
    have hW : g.left ⁻¹ᵁ V ≤ g.left ⁻¹ᵁ V0 := fun _ hz => hle hz
    have hcomm : W.left.homOfLE hW ≫ (g.left ∣_ V0) = (g.left ∣_ V) ≫ Y.left.homOfLE hle := by
      rw [← cancel_mono V0.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
    refine IsPullback.of_right ?_ hcomm (isPullback_morphismRestrict g.left V0).flip
    rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    exact (isPullback_morphismRestrict g.left V).flip
  have hpb1' := hrestrict g1 hle1 a1 t1.left κ1 hpb1
  have hpb2' := hrestrict g2 hle2 a2 t2.left κ2 hpb2
  have hw2 : g2.left ⁻¹ᵁ V ≤ g2.left ⁻¹ᵁ V2 := fun _ hz => hle2 hz
  have hw1 : g1.left ⁻¹ᵁ V ≤ g1.left ⁻¹ᵁ V1 := fun _ hz => hle1 hz
  let κ : V.toScheme ⟶ Z1.X.left := Y.left.homOfLE hle1 ≫ κ1
  have hκet : Etale κ := inferInstanceAs (Etale (Y.left.homOfLE hle1 ≫ κ1))
  have hκbase : κ ≫ Z1.X.hom = V.ι ≫ Y.hom := by
    change (Y.left.homOfLE hle1 ≫ κ1) ≫ Z1.X.hom = _
    rw [Category.assoc, hκ1b, ← Category.assoc, Scheme.homOfLE_ι]
  let Vo : Over 𝐒 := Over.mk (V.ι ≫ Y.hom)
  let Po : Over 𝐒 := Over.mk ((g2.left ⁻¹ᵁ V).ι ≫ W2.hom)
  let po : Po ⟶ Vo := Over.homMk (g2.left ∣_ V) (by
    change (g2.left ∣_ V) ≫ V.ι ≫ Y.hom = (g2.left ⁻¹ᵁ V).ι ≫ W2.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w g2])
  let qo : Po ⟶ X2.X := Over.homMk (W2.left.homOfLE hw2 ≫ a2) (by
    change (W2.left.homOfLE hw2 ≫ a2) ≫ X2.X.hom = (g2.left ⁻¹ᵁ V).ι ≫ W2.hom
    rw [Category.assoc, ha2b, ← Category.assoc, Scheme.homOfLE_ι])
  let ao : Vo ⟶ Z2.X := Over.homMk (Y.left.homOfLE hle2 ≫ κ2) (by
    change (Y.left.homOfLE hle2 ≫ κ2) ≫ Z2.X.hom = V.ι ≫ Y.hom
    rw [Category.assoc, hκ2b, ← Category.assoc, Scheme.homOfLE_ι])
  let ηo : Vo ⟶ Z1.X := Over.homMk κ hκbase
  have hsqo : IsPullback po qo ao t2 := by
    refine IsPullback.of_map (Over.forget 𝐒) ?_ hpb2'.flip
    apply Over.OverMorphism.ext
    exact hpb2'.flip.w
  let σo : (Spec B).asOver 𝐒 ≅ Vo := Over.isoMk σ.symm (by
    change σ.inv ≫ V.ι ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
    exact hstrB.symm)
  have hσ1 : σo.hom ≫ ηo = p1 := by
    apply Over.OverMorphism.ext
    change σ.inv ≫ Y.left.homOfLE hle1 ≫ κ1 = (σ.inv ≫ mu0) ≫ r1 ≫ κ1
    rw [Category.assoc, ← Category.assoc mu0]
    congr 2
    exact (Y.left.homOfLE_homOfLE hV12 inf_le_left).symm
  have hσ2 : σo.hom ≫ ao = p2 := by
    apply Over.OverMorphism.ext
    change σ.inv ≫ Y.left.homOfLE hle2 ≫ κ2 = (σ.inv ≫ mu0) ≫ r2 ≫ κ2
    rw [Category.assoc, ← Category.assoc mu0]
    congr 2
    exact (Y.left.homOfLE_homOfLE hV12 inf_le_right).symm
  let T2 := TauCeti.SplitTorus.groupScheme ℂ (Fin Z2.rank)
  let wo : Vo ⟶ T2.X := σo.inv ≫ w
  have hao : lift wo (ηo ≫ θ.hom) ≫ Z2.action.smul = ao := by
    have h : lift wo (ηo ≫ θ.hom) = σo.inv ≫ lift w (p1 ≫ θ.hom) := by
      rw [comp_lift, ← hσ1, Category.assoc, σo.inv_hom_id_assoc]
    rw [h, Category.assoc, hp, ← hσ2, σo.inv_hom_id_assoc]
  -- The action of the torus of the chart on the second space.
  let := X2.action
  let fi : T2.X ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X2.rank)).X :=
    (Grp.forget (Over 𝐒)).map b2.inv
  have : IsMonHom fi := inferInstanceAs (IsMonHom b2.inv.hom.hom)
  let : ModObj T2.X X2.X := Mod.scalarRestriction fi X2.X
  have ht2m : IsToricMorphism t2 := isToricMorphism_of_embedding t2 b2.hom hsq2
  have heq2 : ((Grp.forget (Over 𝐒)).map b2.hom ⊗ₘ t2) ≫ Z2.action.smul =
      X2.action.smul ≫ t2 := by
    obtain ⟨g', hg', heq⟩ := ht2m
    have : IsOpenImmersion Z2.embedding.left := Z2.embedding_isOpenImmersion
    have : Mono Z2.embedding.left := inferInstance
    have : Mono Z2.embedding := Over.mono_of_mono_left _
    have h : (Grp.forget (Over 𝐒)).map g' = (Grp.forget (Over 𝐒)).map b2.hom :=
      (cancel_mono Z2.embedding).mp (hg'.symm.trans hsq2)
    rw [h] at heq
    exact heq
  have : IsModHom T2.X t2 := by
    refine ⟨?_⟩
    have hfi : fi ≫ (Grp.forget (Over 𝐒)).map b2.hom = 𝟙 T2.X := by
      exact ((Grp.forget (Over 𝐒)).mapIso b2).inv_hom_id
    have h := equivariant_comp_scalar (G := T2.X) (ψ0 := 𝟙 T2.X) (ψi := fi)
      (Category.id_comp fi).symm hfi heq2
    rw [id_whiskerRight, Category.id_comp] at h
    rw [show γ[T2.X, X2.X] = (fi ▷ X2.X) ≫ X2.action.smul from
      Mod.scalarRestriction_smul fi X2.X]
    exact (Category.assoc _ _ _).trans h
  have htw := isPullback_smul (G := T2.X) hsqo wo⁻¹ wo (mul_inv_cancel wo) (inv_mul_cancel wo)
  have hback : wo⁻¹ • ao = ηo ≫ θ.hom := by
    have h : ao = wo • (ηo ≫ θ.hom) := hao.symm
    rw [h, inv_smul_smul]
  rw [hback] at htw
  have hfinal : IsPullback po ((po ≫ wo⁻¹) • qo) ηo (t2 ≫ θ.inv) := by
    refine htw.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) θ.symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  have hfinal' := (hfinal.map (Over.forget 𝐒)).flip
  -- Assembly.
  let a2' : (g2.left ⁻¹ᵁ V).toScheme ⟶ X2.X.left := ((po ≫ wo⁻¹) • qo).left
  have ha2' : a2' ≫ X2.X.hom = (g2.left ⁻¹ᵁ V).ι ≫ W2.hom := Over.w ((po ≫ wo⁻¹) • qo)
  have hsq2' : X2.embedding ≫ (t2 ≫ θ.inv) =
      (Grp.forget (Over 𝐒)).map (b2 ≪≫ gT.symm).hom ≫ Z1.embedding := by
    have h : Z2.embedding ≫ θ.inv = (Grp.forget (Over 𝐒)).map gT.inv ≫ Z1.embedding :=
      (Iso.comp_inv_eq θ).mpr
        (((((Grp.forget (Over 𝐒)).mapIso gT).inv_hom_id_assoc Z2.embedding).symm.trans
          (congrArg ((Grp.forget (Over 𝐒)).map gT.inv ≫ ·) hθT.symm)).trans
          (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.inv) hsq2).trans
      ((Category.assoc _ _ _).trans ((congrArg ((Grp.forget (Over 𝐒)).map b2.hom ≫ ·) h).trans
        (Category.assoc _ _ _).symm)))
  have hva : ∀ v : V.toScheme, v.1 ∈ UY ↔ κ v ∈ Set.range Z1.embedding.left := by
    intro v
    have h : ((Y.left.homOfLE hle1) v).1 = v.1 :=
      congrArg (fun m => m v) (Y.left.homOfLE_ι hle1)
    exact (iff_of_eq (congrArg (· ∈ UY) h.symm)).trans (hUY1 _)
  have hwa1 : ∀ z : (g1.left ⁻¹ᵁ V).toScheme, z.1 ∈ U1 ↔ g1.left z.1 ∈ UY :=
    fun z => hU1 ⟨z.1, hw1 z.2⟩
  have hwa2 : ∀ z : (g2.left ⁻¹ᵁ V).toScheme, z.1 ∈ U2 ↔ g2.left z.1 ∈ UY :=
    fun z => hU2 ⟨z.1, hw2 z.2⟩
  exact ⟨V, hqV, Z1, X1, X2, t1, t2 ≫ θ.inv, b1, b2 ≪≫ gT.symm, κ,
    W1.left.homOfLE hw1 ≫ a1, a2', hκet, hκbase,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha1b).trans
      (by rw [← Category.assoc, Scheme.homOfLE_ι])),
    ha2', hsq1, hsq2', hpb1', hfinal', hva, hwa1, hwa2⟩

end HodgeAtoms
