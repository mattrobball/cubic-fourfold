module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardCompIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- The comparison of right adjoints, read through the counits. -/
theorem rightAdjointComparison_hom_counit {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ : B ⥤ A} {R₁ : A ⥤ B} {L₂ : A ⥤ C} {R₂ : C ⥤ A} {L : B ⥤ C} {R : C ⥤ B}
    (ε₁ : R₁ ⋙ L₁ ⟶ 𝟭 A) (ε₂ : R₂ ⋙ L₂ ⟶ 𝟭 C) (ε : R ⋙ L ⟶ 𝟭 C)
    (η : L₁ ⋙ L₂ ≅ L) (u : R ≅ R₂ ⋙ R₁) (N : C)
    (h : L.map (u.inv.app N) ≫ ε.app N =
      η.inv.app (R₁.obj (R₂.obj N)) ≫ L₂.map (ε₁.app (R₂.obj N)) ≫ ε₂.app N) :
    L₂.map (L₁.map (u.hom.app N)) ≫ L₂.map (ε₁.app (R₂.obj N)) ≫ ε₂.app N =
      η.hom.app (R.obj N) ≫ ε.app N := by
  have h' : L₂.map (ε₁.app (R₂.obj N)) ≫ ε₂.app N =
      η.hom.app (R₁.obj (R₂.obj N)) ≫ L.map (u.inv.app N) ≫ ε.app N := by
    rw [h, Iso.hom_inv_id_app_assoc]
  have hn := η.hom.naturality_assoc (u.hom.app N) (L.map (u.inv.app N) ≫ ε.app N)
  have hu : L.map (u.hom.app N) ≫ L.map (u.inv.app N) ≫ ε.app N = ε.app N := by
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h']
  exact hn.trans (congrArg (fun k => η.hom.app (R.obj N) ≫ k) hu)

/-- Associativity of the comparisons of right adjoints, from that of the left adjoints. -/
theorem rightAdjointComparison_assoc {S P C Z : Type*} [Category* S] [Category* P] [Category* C]
    [Category* Z] {Lp : S ⥤ P} {Rp : P ⥤ S} {Li : P ⥤ C} {Ri : C ⥤ P} {Ls : C ⥤ Z} {Rs : Z ⥤ C}
    {Lf : S ⥤ C} {Rf : C ⥤ S} {Lt : P ⥤ Z} {Rt : Z ⥤ P} {Lg : S ⥤ Z} {Rg : Z ⥤ S}
    (ap : Lp ⊣ Rp) (ai : Li ⊣ Ri) (as : Ls ⊣ Rs) (εf : Rf ⋙ Lf ⟶ 𝟭 C) (εt : Rt ⋙ Lt ⟶ 𝟭 Z)
    (εg : Rg ⋙ Lg ⟶ 𝟭 Z)
    (ηf : Lp ⋙ Li ≅ Lf) (ηg : Lf ⋙ Ls ≅ Lg) (ηt : Li ⋙ Ls ≅ Lt) (ηg' : Lp ⋙ Lt ≅ Lg)
    (uf : Rf ≅ Ri ⋙ Rp) (ug : Rg ≅ Rs ⋙ Rf) (ut : Rt ≅ Rs ⋙ Ri) (ug' : Rg ≅ Rt ⋙ Rp) (N : Z)
    (hη : ∀ M : S, Ls.map (ηf.hom.app M) ≫ ηg.hom.app M =
      ηt.hom.app (Lp.obj M) ≫ ηg'.hom.app M)
    (hf : Li.map (Lp.map (uf.hom.app (Rs.obj N))) ≫ Li.map (ap.counit.app (Ri.obj (Rs.obj N))) ≫
      ai.counit.app (Rs.obj N) = ηf.hom.app (Rf.obj (Rs.obj N)) ≫ εf.app (Rs.obj N))
    (hg : Ls.map (Lf.map (ug.hom.app N)) ≫ Ls.map (εf.app (Rs.obj N)) ≫ as.counit.app N =
      ηg.hom.app (Rg.obj N) ≫ εg.app N)
    (ht : Ls.map (Li.map (ut.hom.app N)) ≫ Ls.map (ai.counit.app (Rs.obj N)) ≫ as.counit.app N =
      ηt.hom.app (Rt.obj N) ≫ εt.app N)
    (hg' : Lt.map (Lp.map (ug'.hom.app N)) ≫ Lt.map (ap.counit.app (Rt.obj N)) ≫ εt.app N =
      ηg'.hom.app (Rg.obj N) ≫ εg.app N) :
    ug.hom.app N ≫ uf.hom.app (Rs.obj N) = ug'.hom.app N ≫ Rp.map (ut.hom.app N) := by
  apply (ap.homEquiv _ _).symm.injective
  apply (ai.homEquiv _ _).symm.injective
  apply (as.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have h1 := congrArg (fun k => Ls.map k ≫ as.counit.app N) hf
  simp only [Functor.map_comp, Category.assoc] at h1
  have n1 := congrArg (fun k => Ls.map k) (ηf.hom.naturality (ug.hom.app N))
  simp only [Functor.map_comp, Functor.comp_map] at n1
  have n2 := congrArg (fun k => Ls.map (Li.map k)) (ap.counit.naturality (ut.hom.app N))
  simp only [Functor.map_comp, Functor.comp_map, Functor.id_map] at n2
  have n3 := ηt.hom.naturality (ap.counit.app (Rt.obj N))
  have n4 := ηt.hom.naturality (Lp.map (ug'.hom.app N))
  simp only [Functor.comp_map] at n3 n4
  have l : Ls.map (Li.map (Lp.map (ug.hom.app N))) ≫
      Ls.map (Li.map (Lp.map (uf.hom.app (Rs.obj N)))) ≫
      Ls.map (Li.map (ap.counit.app (Ri.obj (Rs.obj N)))) ≫
      Ls.map (ai.counit.app (Rs.obj N)) ≫ as.counit.app N =
      Ls.map (ηf.hom.app (Rg.obj N)) ≫ ηg.hom.app (Rg.obj N) ≫ εg.app N :=
    (congrArg (fun k => Ls.map (Li.map (Lp.map (ug.hom.app N))) ≫ k) h1).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n1)).trans
        ((Category.assoc _ _ _).trans (congrArg (fun k => Ls.map (ηf.hom.app (Rg.obj N)) ≫ k) hg)))
  have r : Ls.map (Li.map (Lp.map (ug'.hom.app N))) ≫
      Ls.map (Li.map (Lp.map (Rp.map (ut.hom.app N)))) ≫
      Ls.map (Li.map (ap.counit.app (Ri.obj (Rs.obj N)))) ≫
      Ls.map (ai.counit.app (Rs.obj N)) ≫ as.counit.app N =
      ηt.hom.app (Lp.obj (Rg.obj N)) ≫ ηg'.hom.app (Rg.obj N) ≫ εg.app N := by
    refine (congrArg (fun k => Ls.map (Li.map (Lp.map (ug'.hom.app N))) ≫ k)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n2).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun k => Ls.map (Li.map (ap.counit.app (Rt.obj N))) ≫ k) ht))))).trans ?_
    refine (congrArg (fun k => Ls.map (Li.map (Lp.map (ug'.hom.app N))) ≫ k)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n3).trans
        (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n4).trans
      ((Category.assoc _ _ _).trans (congrArg (fun k => ηt.hom.app (Lp.obj (Rg.obj N)) ≫ k) hg')))
  exact l.trans (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hη (Rg.obj N))).trans
    (Category.assoc _ _ _))).trans r.symm)

/-- The composition isomorphisms of derived direct images are associative. -/
theorem derivedPushforwardCompIso_assoc {Z C P S : Scheme.{u}} (s : Z ⟶ C) (i : C ⟶ P) (p : P ⟶ S)
    (σ : Z ⟶ P) (f : C ⟶ S) (g : Z ⟶ S) (hσ : s ≫ i = σ) (hf : i ≫ p = f) (hg : s ≫ f = g)
    (hg' : σ ≫ p = g) (K : DerivedCategory Z.Modules) :
    (derivedPushforwardCompIso g s f hg).hom.app K ≫ (derivedPushforwardCompIso f i p hf).hom.app _ =
      (derivedPushforwardCompIso g σ p hg').hom.app K ≫
        R[p].map ((derivedPushforwardCompIso σ s i hσ).hom.app K) := by
  subst hσ hf hg
  have hc : ∀ {A B E : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ E) (N : DerivedCategory A.Modules), _ :=
    fun a b N => rightAdjointComparison_hom_counit (Scheme.Modules.derivedAdjunction b).counit
      (Scheme.Modules.derivedAdjunction a).counit (Scheme.Modules.derivedAdjunction (a ≫ b)).counit
      (Scheme.Modules.derivedPullbackComp a b) (derivedPushforwardCompIso (a ≫ b) a b rfl) N
      (Scheme.Modules.derivedPushforwardCompIso_inv_counit a b N)
  refine rightAdjointComparison_assoc (Scheme.Modules.derivedAdjunction p) (Scheme.Modules.derivedAdjunction i)
    (Scheme.Modules.derivedAdjunction s) (Scheme.Modules.derivedAdjunction (i ≫ p)).counit
    (Scheme.Modules.derivedAdjunction (s ≫ i)).counit
    (Scheme.Modules.derivedAdjunction (s ≫ i ≫ p)).counit
    (Scheme.Modules.derivedPullbackComp i p) (Scheme.Modules.derivedPullbackComp s (i ≫ p))
    (Scheme.Modules.derivedPullbackComp s i) (Scheme.Modules.derivedPullbackComp (s ≫ i) p)
    (derivedPushforwardCompIso (i ≫ p) i p rfl) (derivedPushforwardCompIso (s ≫ i ≫ p) s (i ≫ p) rfl)
    (derivedPushforwardCompIso (s ≫ i) s i rfl) (derivedPushforwardCompIso (s ≫ i ≫ p) (s ≫ i) p hg')
    K (fun M => ?_) (hc i p _) (hc s (i ≫ p) K) (hc s i K) (hc (s ≫ i) p K)
  have h := NatTrans.congr_app (Scheme.Modules.derivedPullbackComp_assoc s i p) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app] at h
  exact (h.trans (Category.id_comp _)).symm

end HodgeAtoms
