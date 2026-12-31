module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.quotient_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- Coherence of the pullback comparisons for a composite of three morphisms. -/
private theorem pullbackComp_three {W Y Z X : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (r : Z ⟶ X)
    (g' : W ⟶ Z) (hg : f ≫ g = g') (p : Y ⟶ X) (hp : g ≫ r = p) (q : W ⟶ X)
    (h1 : f ≫ p = q) (h2 : g' ≫ r = q) (M : X.Modules) :
    (pullback f).map ((pullbackCongr hp).inv.app M ≫ (pullbackComp g r).inv.app M) ≫
        (pullbackComp f g).hom.app ((pullback r).obj M) ≫
        (pullbackCongr hg).hom.app ((pullback r).obj M) =
      (pullbackComp f p).hom.app M ≫ (pullbackCongr h1).hom.app M ≫
        (pullbackCongr h2.symm).hom.app M ≫ (pullbackComp g' r).inv.app M := by
  subst hg hp h2
  have h := pseudofunctor_associativity_app f g r M
  rw [← cancel_mono ((pullbackComp (f ≫ g) r).hom.app M)]
  rw [← cancel_epi ((pullbackComp f (g ≫ r)).inv.app M)]
  simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc]
  simp only [NatTrans.id_app, Category.id_comp, Category.comp_id]
  rw [h]

/-- Transporting along an equality of morphisms and back is the identity. -/
private theorem pullbackCongr_hom_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (h' : g = f) (M : Y.Modules) {Z : X.Modules} (t : (pullback f).obj M ⟶ Z) :
    (pullbackCongr h).hom.app M ≫ (pullbackCongr h').hom.app M ≫ t = t := by
  subst h
  simp [pullbackCongr]

/-- Comparing two presentations of quotients through the same morphism `t`. -/
private theorem compare_quotients {C : Type*} [Category C] {A B1 B2 B D E X Y A' C1 C2 B' : C}
    (p1 : A ⟶ B1) (p2 : B1 ⟶ B2) (p3 : B2 ⟶ B) (fa : B ⟶ D) (t : D ⟶ E)
    (α1 : A' ≅ C1) (α2 : C1 ≅ C2) (α3 : C2 ≅ B') (fq : B' ⟶ D) (g : B ⟶ B') (hg : fa = g ≫ fq)
    (ea : X ≅ E) (eq : Y ≅ E) (sa : A ⟶ X) (sq : A' ⟶ Y)
    (hea : sa ≫ ea.hom = p1 ≫ p2 ≫ p3 ≫ fa ≫ t)
    (heq : sq ≫ eq.hom = α1.hom ≫ α2.hom ≫ α3.hom ≫ fq ≫ t) :
    sa ≫ ea.hom ≫ eq.inv = (p1 ≫ p2 ≫ p3 ≫ g ≫ α3.inv ≫ α2.inv ≫ α1.inv) ≫ sq := by
  rw [← cancel_mono eq.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, heq, hea, hg,
    Iso.inv_hom_id_assoc]

/-- One leg of the transport: a morphism `cY` over `c` which factors through the projective
bundle map of `μ` pulls the quotient `s` back to `μ` followed by the quotient of the middle
bundle. -/
private theorem quotientTransportLeg {P X W Y : Scheme.{u}} (c : P ⟶ X)
    (F : QuasicoherentSheaf X) (D' : QuasicoherentSheaf P)
    (μ : (pullback c).obj F.obj ⟶ D'.obj) [Epi μ]
    (h : W ⟶ P) (cY : W ⟶ Y)
    (i' : Y ⟶ ((gradedSymmetricAlgebra X).obj F).obj.relativeProj)
    (j' : W ⟶ ((gradedSymmetricAlgebra P).obj D').obj.relativeProj)
    (hj' : j' ≫ ((gradedSymmetricAlgebra P).obj D').obj.relativeProjToBase = h)
    (p : Y ⟶ X) (hp : i' ≫ ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase = p)
    (hcY : cY ≫ p = h ≫ c)
    (φ : ((QuasicoherentSheaf.pullback c).obj F).obj ⟶ D'.obj) [Epi φ]
    (hm : eqToHom (QuasicoherentSheaf.pullback_obj_obj c F).symm ≫ φ = μ)
    (k : ((gradedSymmetricAlgebra P).obj D').obj.relativeProj ⟶
      ((gradedSymmetricAlgebra X).obj F).obj.relativeProj)
    (hk : k = projectiveBundle.mapOfEpi φ ≫ projectiveBundle.pullbackHom c F)
    (heq : cY ≫ i' = j' ≫ k) :
    ∃ e : (pullback cY).obj ((pullback i').obj
          (((gradedSymmetricAlgebra X).obj F).obj.relativeProjTwistingSheaf 1)) ≅
        (pullback j').obj (((gradedSymmetricAlgebra P).obj D').obj.relativeProjTwistingSheaf 1),
      (pullback cY).map ((pullbackCongr hp).inv.app F.obj ≫
          (pullbackComp i' _).inv.app F.obj ≫ (pullback i').map (relProjDegreeOneQuotient F)) ≫
          e.hom =
        (pullbackComp cY p).hom.app F.obj ≫ (pullbackCongr hcY).hom.app F.obj ≫
          (pullbackComp h c).inv.app F.obj ≫ (pullback h).map μ ≫
          (pullbackCongr hj').inv.app D'.obj ≫ (pullbackComp j' _).inv.app D'.obj ≫
          (pullback j').map (relProjDegreeOneQuotient D') := by
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback c F D' φ μ hm k hk
  have : D'.obj.IsQuasicoherent := D'.property
  have hD' : Epi (relProjDegreeOneQuotient D') := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.epi_universalQuotient P D'.obj
  have hψepi : Epi ψ := by
    have hμ : ∀ {Z : Scheme.{u}} (f : Z ⟶ P) {M N : P.Modules} (ν : M ⟶ N) [Epi ν],
        Epi ((pullback f).map ν) := fun f _ _ ν _ => inferInstance
    have := hμ ((gradedSymmetricAlgebra P).obj D').obj.relativeProjToBase
      (M := (pullback c).obj F.obj) (N := D'.obj) μ
    have : Epi ((pullback ((gradedSymmetricAlgebra P).obj D').obj.relativeProjToBase).map μ ≫
        relProjDegreeOneQuotient D') := epi_comp _ _
    rw [← hψ] at this
    have : Epi (((pullbackComp _ c).hom.app F.obj ≫ (pullbackCongr w.symm).hom.app F.obj ≫
        (pullbackComp k _).inv.app F.obj ≫ (pullback k).map (relProjDegreeOneQuotient F)) ≫ ψ) := by
      simpa only [Category.assoc] using this
    exact epi_of_epi ((pullbackComp _ c).hom.app F.obj ≫ (pullbackCongr w.symm).hom.app F.obj ≫
      (pullbackComp k _).inv.app F.obj ≫ (pullback k).map (relProjDegreeOneQuotient F)) ψ
  have hψiso : IsIso ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ψ
  have hc : h ≫ c = (j' ≫ k) ≫ ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase := by
    rw [Category.assoc, w, ← Category.assoc, hj']
  have hbase : (pullbackComp k _).inv.app F.obj ≫ (pullback k).map (relProjDegreeOneQuotient F) ≫
        ψ =
      (pullbackCongr w).hom.app F.obj ≫ (pullbackComp _ c).inv.app F.obj ≫
        (pullback _).map μ ≫ relProjDegreeOneQuotient D' := by
    rw [← hψ]
    symm
    refine (congrArg (fun z => (pullbackCongr w).hom.app F.obj ≫ z)
      (Iso.inv_hom_id_app_assoc _ _ _)).trans ?_
    exact pullbackCongr_hom_hom_app w w.symm F.obj _
  have hq := quotient_pullback_comp j' k
    ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase
    ((gradedSymmetricAlgebra P).obj D').obj.relativeProjToBase h c w hj' hc
    (M := F.obj) (N := D'.obj) (N' := D'.obj) μ (𝟙 D'.obj) μ (Category.comp_id μ)
    (relProjDegreeOneQuotient F) (relProjDegreeOneQuotient D')
    ((pullbackCongr hj').inv.app D'.obj ≫ (pullbackComp j' _).inv.app D'.obj ≫
      (pullback j').map (relProjDegreeOneQuotient D'))
    ψ (𝟙 _) hbase (by
      erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id_app_assoc])
  refine ⟨(pullbackComp cY i').app _ ≪≫ (pullbackCongr heq).app _ ≪≫
    ((pullbackComp j' k).app _).symm ≪≫ (pullback j').mapIso (asIso ψ), ?_⟩
  rw [← hq]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    asIso_hom, Category.comp_id]
  have n1 : (pullback cY).map ((pullback i').map (relProjDegreeOneQuotient F)) ≫
        (pullbackComp cY i').hom.app _ =
      (pullbackComp cY i').hom.app _ ≫ (pullback (cY ≫ i')).map (relProjDegreeOneQuotient F) :=
    (pullbackComp cY i').hom.naturality _
  have n2 : (pullback (cY ≫ i')).map (relProjDegreeOneQuotient F) ≫
        (pullbackCongr heq).hom.app _ =
      (pullbackCongr heq).hom.app _ ≫ (pullback (j' ≫ k)).map (relProjDegreeOneQuotient F) :=
    (pullbackCongr heq).hom.naturality _
  have coh := pullbackComp_three cY i' _ (j' ≫ k) heq p hp (h ≫ c) hcY hc.symm F.obj
  have key : (pullback cY).map ((pullbackCongr hp).inv.app F.obj ≫
        (pullbackComp i' _).inv.app F.obj ≫ (pullback i').map (relProjDegreeOneQuotient F)) ≫
        (pullbackComp cY i').hom.app _ ≫ (pullbackCongr heq).hom.app _ =
      (pullbackComp cY p).hom.app F.obj ≫ (pullbackCongr hcY).hom.app F.obj ≫
        (pullbackCongr hc).hom.app F.obj ≫ (pullbackComp (j' ≫ k) _).inv.app F.obj ≫
        (pullback (j' ≫ k)).map (relProjDegreeOneQuotient F) := by
    rw [← Category.assoc ((pullbackCongr hp).inv.app F.obj), Functor.map_comp, Category.assoc,
      reassoc_of% n1, n2, reassoc_of% coh]
  rw [reassoc_of% key]
  erw [Iso.inv_hom_id_app_assoc]

/-- The comparison of `exists_quotient_transport_of_projectiveBundle`, stated for the quotient
`p^* F ⟶ i^* 𝒪(1)` obtained from the universal quotient. -/
theorem exists_canonical_quotient_transport_of_projectiveBundle {P X W Y : Scheme.{u}} (a q : P ⟶ X)
    (F : QuasicoherentSheaf X) (D' : QuasicoherentSheaf P)
    [F.obj.IsQuasicoherent] [D'.obj.IsQuasicoherent]
    (μa : (pullback a).obj F.obj ⟶ D'.obj) (μq : (pullback q).obj F.obj ⟶ D'.obj)
    [Epi μa] [Epi μq] [IsIso μa] [IsIso μq]
    (h : W ⟶ P) (aY qY : W ⟶ Y) (p : Y ⟶ X) (haY : aY ≫ p = h ≫ a) (hqY : h ≫ q = qY ≫ p)
    (i : Y ⟶ Scheme.Modules.projectiveBundle (F.obj : X.Modules)) (hi : i ≫ Scheme.Modules.projectiveBundleπ (F.obj : X.Modules) = p)
    (j : W ⟶ Scheme.Modules.projectiveBundle (D'.obj : P.Modules)) (hj : j ≫ Scheme.Modules.projectiveBundleπ (D'.obj : P.Modules) = h)
    (haj : aY ≫ i = j ≫ Scheme.Modules.projectiveBundleMap a F.obj D'.obj μa)
    (hqj : qY ≫ i = j ≫ Scheme.Modules.projectiveBundleMap q F.obj D'.obj μq) :
    let i' := i ≫ (projectiveBundleIsoRelativeProj F).hom
    let L := (pullback i').obj
      (((gradedSymmetricAlgebra X).obj F).obj.relativeProjTwistingSheaf 1)
    ∀ hp : i' ≫ ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase = p,
    ∃ s : (pullback p).obj F.obj ⟶ L,
      s = (pullbackCongr hp).inv.app F.obj ≫ (pullbackComp i' _).inv.app F.obj ≫
        (pullback i').map (relProjDegreeOneQuotient F) ∧ Epi s ∧
      ∃ θ : (pullback aY).obj L ≅ (pullback qY).obj L,
        (pullback aY).map s ≫ θ.hom =
          ((pullbackComp aY p).hom.app F.obj ≫ (pullbackCongr haY).hom.app F.obj ≫
            (pullbackComp h a).inv.app F.obj ≫ (pullback h).map (μa ≫ inv μq) ≫
            (pullbackComp h q).hom.app F.obj ≫ (pullbackCongr hqY).hom.app F.obj ≫
            (pullbackComp qY p).inv.app F.obj) ≫ (pullback qY).map s := by
  intro i' L hp
  let j' := j ≫ (projectiveBundleIsoRelativeProj D').hom
  have hj' : j' ≫ ((gradedSymmetricAlgebra P).obj D').obj.relativeProjToBase = h := by
    rw [Category.assoc, projectiveBundleIsoRelativeProj_toBase, hj]
  have leg : ∀ (c : P ⟶ X) (μ : (pullback c).obj F.obj ⟶ D'.obj) [Epi μ] (cY : W ⟶ Y)
      (hcY : cY ≫ p = h ≫ c),
      cY ≫ i = j ≫ Scheme.Modules.projectiveBundleMap c F.obj D'.obj μ →
      ∃ e : (pullback cY).obj L ≅
          (pullback j').obj (((gradedSymmetricAlgebra P).obj D').obj.relativeProjTwistingSheaf 1),
        (pullback cY).map ((pullbackCongr hp).inv.app F.obj ≫
            (pullbackComp i' _).inv.app F.obj ≫ (pullback i').map (relProjDegreeOneQuotient F)) ≫
            e.hom =
          (pullbackComp cY p).hom.app F.obj ≫ (pullbackCongr hcY).hom.app F.obj ≫
            (pullbackComp h c).inv.app F.obj ≫ (pullback h).map μ ≫
            (pullbackCongr hj').inv.app D'.obj ≫ (pullbackComp j' _).inv.app D'.obj ≫
            (pullback j').map (relProjDegreeOneQuotient D') := by
    intro c μ _ cY hcY hmap
    obtain ⟨φ, hφ, hm, k, hk, hsq⟩ := projectiveBundleMap_relativeProj_square_epi c F D' μ
    have heq : cY ≫ i' = j' ≫ k := by
      simp only [i', j', ← Category.assoc, hmap]
      simp only [Category.assoc, hsq]
    exact quotientTransportLeg c F D' μ h cY i' j' hj' p hp hcY φ hm k hk heq
  obtain ⟨ea, hea⟩ := leg a μa aY haY haj
  obtain ⟨eq, heq⟩ := leg q μq qY hqY.symm hqj
  have : F.obj.IsQuasicoherent := F.property
  have hF : Epi (relProjDegreeOneQuotient F) := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.epi_universalQuotient X F.obj
  have e1 : Epi ((pullbackCongr hp).inv.app F.obj) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((pullbackCongr hp).app F.obj).isIso_inv
  have e2 : Epi ((pullbackComp i' ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase).inv.app
      F.obj) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((pullbackComp i' _).app F.obj).isIso_inv
  have e3 : Epi ((pullback i').map (relProjDegreeOneQuotient F)) := by
    have hmap : ∀ {Z : Scheme.{u}} (f : Z ⟶ ((gradedSymmetricAlgebra X).obj F).obj.relativeProj)
        {M N : ((gradedSymmetricAlgebra X).obj F).obj.relativeProj.Modules} (ν : M ⟶ N) [Epi ν],
        Epi ((pullback f).map ν) := fun f _ _ ν _ => inferInstance
    exact hmap i' _
  refine ⟨_, rfl, epi_comp' e1 (epi_comp' e2 e3), ea ≪≫ eq.symm, ?_⟩
  have hμ : (pullback h).map μa = (pullback h).map (μa ≫ inv μq) ≫ (pullback h).map μq :=
    (congrArg (pullback h).map (show μa = (μa ≫ inv μq) ≫ μq from
      ((Category.assoc _ _ _).trans ((congrArg (fun z => μa ≫ z) (IsIso.inv_hom_id μq)).trans
        (Category.comp_id _))).symm)).trans (Functor.map_comp _ _ _)
  exact compare_quotients _ _ _ _ _ ((pullbackComp qY p).app F.obj)
    ((pullbackCongr hqY.symm).app F.obj) ((pullbackComp h q).app F.obj).symm _ _ hμ ea eq _ _
    hea heq

/-- Let a morphism into a projective bundle `P(F)` be moved by `aY` and `qY` through the
projective bundle maps of two isomorphisms from `a^*F` and `q^*F` to the same sheaf. Then the
pullback `L` of `𝒪(1)` carries an isomorphism `aY^*L ≅ qY^*L` compatible with the pulled back
isomorphism of `F` and the quotient `p^*F ⟶ L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.projective_bundle_quotient_transport"]
theorem exists_quotient_transport_of_projectiveBundle {P X W Y : Scheme.{u}} (a q : P ⟶ X)
    (F : QuasicoherentSheaf X) (D' : QuasicoherentSheaf P)
    [F.obj.IsQuasicoherent] [D'.obj.IsQuasicoherent]
    (μa : (pullback a).obj F.obj ⟶ D'.obj) (μq : (pullback q).obj F.obj ⟶ D'.obj)
    [Epi μa] [Epi μq] [IsIso μa] [IsIso μq]
    (h : W ⟶ P) (aY qY : W ⟶ Y) (p : Y ⟶ X) (haY : aY ≫ p = h ≫ a) (hqY : h ≫ q = qY ≫ p)
    (i : Y ⟶ Scheme.Modules.projectiveBundle (F.obj : X.Modules)) (hi : i ≫ Scheme.Modules.projectiveBundleπ (F.obj : X.Modules) = p)
    (j : W ⟶ Scheme.Modules.projectiveBundle (D'.obj : P.Modules)) (hj : j ≫ Scheme.Modules.projectiveBundleπ (D'.obj : P.Modules) = h)
    (haj : aY ≫ i = j ≫ Scheme.Modules.projectiveBundleMap a F.obj D'.obj μa)
    (hqj : qY ≫ i = j ≫ Scheme.Modules.projectiveBundleMap q F.obj D'.obj μq) :
    let i' := i ≫ (projectiveBundleIsoRelativeProj F).hom
    let L := (pullback i').obj
      (((gradedSymmetricAlgebra X).obj F).obj.relativeProjTwistingSheaf 1)
    ∃ s : (pullback p).obj F.obj ⟶ L, Epi s ∧
      ∃ θ : (pullback aY).obj L ≅ (pullback qY).obj L,
        (pullback aY).map s ≫ θ.hom =
          ((pullbackComp aY p).hom.app F.obj ≫ (pullbackCongr haY).hom.app F.obj ≫
            (pullbackComp h a).inv.app F.obj ≫ (pullback h).map (μa ≫ inv μq) ≫
            (pullbackComp h q).hom.app F.obj ≫ (pullbackCongr hqY).hom.app F.obj ≫
            (pullbackComp qY p).inv.app F.obj) ≫ (pullback qY).map s := by
  intro i' L
  have hp : i' ≫ ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase = p := by
    rw [Category.assoc, projectiveBundleIsoRelativeProj_toBase, hi]
  have hcanon := exists_canonical_quotient_transport_of_projectiveBundle a q F D' μa μq h aY qY p
    haY hqY i hi j hj haj hqj hp
  obtain ⟨s, -, hs, ht⟩ := hcanon
  exact ⟨s, hs, ht⟩

/-- Two transports along equalities of morphisms compose to one transport. -/
private theorem pullbackCongr_inv_hom_app {X Y : Scheme.{u}} {f g h : X ⟶ Y} (hf : h = f)
    (hg : h = g) (M : Y.Modules) :
    (pullbackCongr hf).inv.app M ≫ (pullbackCongr hg).hom.app M =
      (pullbackCongr (hf.symm.trans hg)).hom.app M := by
  subst hf hg
  simp [pullbackCongr]

/-- Comparing two quotients that are both presented by the same morphism `s`. -/
private theorem compare_quotients_of_common {C : Type*} [Category C]
    {A S Y Ya Yb Ba Bb La Lb Ra Rb : C} (α : A ≅ Y) (α₂ : Y ≅ Ya) (α₃ : Ya ≅ Ba) (β₂ : Y ≅ Yb)
    (β₃ : Yb ≅ Bb) (eva : Ba ⟶ La) (evb : Bb ⟶ Lb) (ρa : La ≅ Ra) (ρb : Lb ≅ Rb) (s : A ⟶ S)
    (ea : S ≅ Ra) (eb : S ≅ Rb)
    (ha : s ≫ ea.hom = α.hom ≫ α₂.hom ≫ α₃.hom ≫ eva ≫ ρa.hom)
    (hb : s ≫ eb.hom = α.hom ≫ β₂.hom ≫ β₃.hom ≫ evb ≫ ρb.hom) :
    eva ≫ (ρa ≪≫ ea.symm ≪≫ eb ≪≫ ρb.symm).hom =
      (α₃.inv ≫ (α₂.inv ≫ β₂.hom) ≫ β₃.hom) ≫ evb := by
  have h1 : s = α.hom ≫ α₂.hom ≫ α₃.hom ≫ eva ≫ ρa.hom ≫ ea.inv := by
    rw [← cancel_mono ea.hom, ha]
    simp
  have h2 : s ≫ eb.hom ≫ ρb.inv = α.hom ≫ β₂.hom ≫ β₃.hom ≫ evb := by
    rw [reassoc_of% hb]
    simp
  rw [← cancel_epi (α.hom ≫ α₂.hom ≫ α₃.hom)]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← h2, h1]
  simp only [Category.assoc]

/-- One leg of the comparison: a morphism `cY` to the projective bundle that factors through the
morphism defined by a quotient `ev` onto an invertible sheaf pulls the universal quotient back to
the pullback of `ev`. -/
private theorem quotientLeg_of_factorization {W X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : QuasicoherentSheaf Y) (L : QuasicoherentSheaf X)
    [E.obj.IsQuasicoherent] [L.obj.IsQuasicoherent] [SheafOfModules.isInvertible X L.obj]
    (ev : (pullback f).obj E.obj ⟶ L.obj) [Epi ev]
    (j : X ⟶ Scheme.Modules.projectiveBundle (L.obj : X.Modules))
    (hj : j ≫ Scheme.Modules.projectiveBundleπ (L.obj : X.Modules) = 𝟙 X)
    (i' : Scheme.Modules.projectiveBundle (E.obj : Y.Modules) ⟶
      ((gradedSymmetricAlgebra Y).obj E).obj.relativeProj)
    (hi' : i' = (projectiveBundleIsoRelativeProj E).hom)
    (hp : i' ≫ ((gradedSymmetricAlgebra Y).obj E).obj.relativeProjToBase =
      Scheme.Modules.projectiveBundleπ (E.obj : Y.Modules))
    (cY : W ⟶ Scheme.Modules.projectiveBundle (E.obj : Y.Modules)) (c : W ⟶ X)
    (hcY : cY = c ≫ j ≫ Scheme.Modules.projectiveBundleMap f E.obj L.obj ev) :
    ∃ (hc : cY ≫ Scheme.Modules.projectiveBundleπ (E.obj : Y.Modules) = c ≫ f)
      (R : W.Modules) (ρ : (pullback c).obj L.obj ≅ R)
      (e : (pullback cY).obj ((pullback i').obj
        (((gradedSymmetricAlgebra Y).obj E).obj.relativeProjTwistingSheaf 1)) ≅ R),
      (pullback cY).map ((pullbackCongr hp).inv.app E.obj ≫
          (pullbackComp i' _).inv.app E.obj ≫ (pullback i').map (relProjDegreeOneQuotient E)) ≫
          e.hom =
        (pullbackComp cY _).hom.app E.obj ≫ (pullbackCongr hc).hom.app E.obj ≫
          (pullbackComp c f).inv.app E.obj ≫ (pullback c).map ev ≫ ρ.hom := by
  obtain ⟨φ, hφ, hm, k, hk, hsq⟩ := projectiveBundleMap_relativeProj_square_epi f E L ev
  obtain ⟨j', hj'def⟩ : ∃ j' : X ⟶ ((gradedSymmetricAlgebra X).obj L).obj.relativeProj,
      j' = j ≫ (projectiveBundleIsoRelativeProj L).hom := ⟨_, rfl⟩
  have hj' : j' ≫ ((gradedSymmetricAlgebra X).obj L).obj.relativeProjToBase = 𝟙 X := by
    rw [hj'def, Category.assoc, projectiveBundleIsoRelativeProj_toBase, hj]
  have hq : IsIso (relProjDegreeOneQuotient L) := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.isIso_universalQuotient_of_isInvertible
  have hcj : (c ≫ j') ≫ ((gradedSymmetricAlgebra X).obj L).obj.relativeProjToBase = c := by
    rw [Category.assoc, hj', Category.comp_id]
  have heq : cY ≫ i' = (c ≫ j') ≫ k := by
    rw [hcY, hi', hj'def]
    simp only [Category.assoc]
    exact congrArg (fun z => c ≫ j ≫ z) hsq
  have hπ : Scheme.Modules.projectiveBundleMap f E.obj L.obj ev ≫
      Scheme.Modules.projectiveBundleπ (E.obj : Y.Modules) =
        Scheme.Modules.projectiveBundleπ (L.obj : X.Modules) ≫ f :=
    Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ f E.obj L.obj ev
  have hjf : j ≫ Scheme.Modules.projectiveBundleπ (L.obj : X.Modules) ≫ f = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ f) hj).trans (Category.id_comp f))
  have hc : cY ≫ Scheme.Modules.projectiveBundleπ (E.obj : Y.Modules) = c ≫ f := by
    rw [hcY]
    simp only [Category.assoc]
    exact congrArg (fun z => c ≫ z) ((congrArg (fun z => j ≫ z) hπ).trans hjf)
  obtain ⟨e, he⟩ := quotientTransportLeg f E L ev c cY i' (c ≫ j') hcj _ hp hc φ hm k hk heq
  exact ⟨hc, _, ((pullbackCongr hcj).app L.obj).symm ≪≫
    ((pullbackComp (c ≫ j') _).app L.obj).symm ≪≫
      (pullback (c ≫ j')).mapIso (asIso (relProjDegreeOneQuotient L)), e, he⟩

/-- Two morphisms `a, b` whose pulled back quotients are both presented by the same morphism to the
projective bundle have isomorphic pulled back quotients. -/
private theorem quotient_iso_of_legs {W X Y Z : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    {L : X.Modules} (ev : (pullback f).obj E ⟶ L) (p : Z ⟶ Y) (cY : W ⟶ Z) (a b : W ⟶ X)
    (hab : a ≫ f = b ≫ f) (ha : cY ≫ p = a ≫ f) (hb : cY ≫ p = b ≫ f) {S Ra Rb : W.Modules}
    (s : (pullback cY).obj ((pullback p).obj E) ⟶ S)
    (ρa : (pullback a).obj L ≅ Ra) (ρb : (pullback b).obj L ≅ Rb) (ea : S ≅ Ra) (eb : S ≅ Rb)
    (hea : s ≫ ea.hom = (pullbackComp cY p).hom.app E ≫ (pullbackCongr ha).hom.app E ≫
      (pullbackComp a f).inv.app E ≫ (pullback a).map ev ≫ ρa.hom)
    (heb : s ≫ eb.hom = (pullbackComp cY p).hom.app E ≫ (pullbackCongr hb).hom.app E ≫
      (pullbackComp b f).inv.app E ≫ (pullback b).map ev ≫ ρb.hom) :
    ∃ θ : (pullback a).obj L ≅ (pullback b).obj L,
      (pullback a).map ev ≫ θ.hom =
        ((pullbackComp a f).hom.app E ≫ (pullbackCongr hab).hom.app E ≫
          (pullbackComp b f).inv.app E) ≫ (pullback b).map ev := by
  refine ⟨ρa ≪≫ ea.symm ≪≫ eb ≪≫ ρb.symm, ?_⟩
  refine (compare_quotients_of_common ((pullbackComp cY p).app E) ((pullbackCongr ha).app E)
    ((pullbackComp a f).app E).symm ((pullbackCongr hb).app E)
    ((pullbackComp b f).app E).symm _ _ ρa ρb s ea eb hea heb).trans ?_
  exact congrArg (fun z => ((pullbackComp a f).hom.app E ≫ z ≫
    (pullbackComp b f).inv.app E) ≫ (pullback b).map ev) (pullbackCongr_inv_hom_app ha hb E)

/-- Let `ev : f^*E ⟶ L` be an epimorphism onto an invertible sheaf on `X`, and let `i` be the
morphism from `X` to the projective bundle `P(E)` that it defines. If two morphisms `a, b` to `X`
have the same composite with `i`, then the pulled back quotients `a^*L` and `b^*L` are isomorphic
under the pullback of `E`. -/
theorem exists_quotient_iso_of_comp_projectiveBundleMap_eq {W X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : QuasicoherentSheaf Y) (L : QuasicoherentSheaf X)
    [E.obj.IsQuasicoherent] [L.obj.IsQuasicoherent] [SheafOfModules.isInvertible X L.obj]
    (ev : (pullback f).obj E.obj ⟶ L.obj) [Epi ev]
    (j : X ⟶ Scheme.Modules.projectiveBundle (L.obj : X.Modules))
    (hj : j ≫ Scheme.Modules.projectiveBundleπ (L.obj : X.Modules) = 𝟙 X) (a b : W ⟶ X)
    (hab : a ≫ f = b ≫ f)
    (h : a ≫ j ≫ Scheme.Modules.projectiveBundleMap f E.obj L.obj ev =
      b ≫ j ≫ Scheme.Modules.projectiveBundleMap f E.obj L.obj ev) :
    ∃ θ : (pullback a).obj L.obj ≅ (pullback b).obj L.obj,
      (pullback a).map ev ≫ θ.hom =
        ((pullbackComp a f).hom.app E.obj ≫ (pullbackCongr hab).hom.app E.obj ≫
          (pullbackComp b f).inv.app E.obj) ≫ (pullback b).map ev := by
  obtain ⟨i', hi'⟩ : ∃ i' : Scheme.Modules.projectiveBundle (E.obj : Y.Modules) ⟶
      ((gradedSymmetricAlgebra Y).obj E).obj.relativeProj,
      i' = (projectiveBundleIsoRelativeProj E).hom := ⟨_, rfl⟩
  have hp : i' ≫ ((gradedSymmetricAlgebra Y).obj E).obj.relativeProjToBase =
      Scheme.Modules.projectiveBundleπ (E.obj : Y.Modules) := by
    rw [hi']
    exact projectiveBundleIsoRelativeProj_toBase E
  obtain ⟨cY, hcY⟩ : ∃ cY : W ⟶ Scheme.Modules.projectiveBundle (E.obj : Y.Modules),
      cY = a ≫ j ≫ Scheme.Modules.projectiveBundleMap f E.obj L.obj ev := ⟨_, rfl⟩
  obtain ⟨ha, Ra, ρa, ea, hea⟩ :=
    quotientLeg_of_factorization f E L ev j hj i' hi' hp cY a hcY
  obtain ⟨hb, Rb, ρb, eb, heb⟩ :=
    quotientLeg_of_factorization f E L ev j hj i' hi' hp cY b (hcY.trans h)
  exact quotient_iso_of_legs f E.obj ev _ cY a b hab ha hb _ ρa ρb ea eb hea heb

end HodgeAtoms
