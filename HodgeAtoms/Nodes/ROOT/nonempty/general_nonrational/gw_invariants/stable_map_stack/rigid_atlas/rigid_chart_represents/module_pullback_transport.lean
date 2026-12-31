module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.hyperplane_bridge
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import StacksFrontier.Topology.Sheaves.Functors.Pullback.LocalUnitSections
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

/-- The constant-section ring homomorphism from `ℂ` to global functions on a
`ℂ`-scheme given by its structure morphism to `Spec ℂ`. -/
def constRingHom {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ)) :
    ℂ →+* Γ(X, ⊤) :=
  (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ g.appTop).hom)

/-- Evaluation formula for `constRingHom`. -/
theorem constRingHom_apply {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℂ)) (a : ℂ) :
    constRingHom g a = g.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a) := by rfl

/-- Pulling back a global section along a composite equals pulling back twice and
applying the pullback-composition comparison. -/
theorem pullbackSections_comp_apply {A B C : Scheme.{0}} (θ : A ⟶ B) (f : B ⟶ C)
    (M : C.Modules) (s : Γ(M, ⊤)) :
    (θ ≫ f).pullbackSections M ⊤ s =
      ((Scheme.Modules.pullbackComp θ f).hom.app M).app ⊤
        (θ.pullbackSections ((Scheme.Modules.pullback f).obj M) ⊤
          (f.pullbackSections M ⊤ s)) := by
  simp only [← Scheme.Hom.pullbackSectionsLE_top]
  exact (Scheme.Hom.pullbackSectionsLE_comp_hom ..).symm

/-- Pulling back a `ℂ`-scalar multiple of a global section pulls back the
constant-section scalar along the composed structure morphism. -/
theorem pullbackSectionsLE_const_smul {X Y : Scheme.{0}} (f : Y ⟶ X)
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (a : ℂ) (s : Γ(M, ⊤)) :
    f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge ((constRingHom g a) • s) =
      (constRingHom (f ≫ g) a) • f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s := by
  rw [map_smulₛₗ]
  congr 1
  have h1 : ∀ r : Γ(X, ⊤), (f.appLE ⊤ ⊤ f.preimage_top.ge).hom r = f.appTop r := by
    intro r
    refine Stacks.Topology.sheafOfModules_eq_of_locally_eq
      (SheafOfModules.unit Y.ringCatSheaf) _ _ ?_
    intro y hy
    have hgerm : Y.presheaf.germ ⊤ y hy ((f.appLE ⊤ ⊤ f.preimage_top.ge).hom r) =
        Y.presheaf.germ ⊤ y hy (f.appTop r) := by
      show Y.presheaf.germ ⊤ y hy
          (Y.presheaf.map (homOfLE f.preimage_top.ge).op ((f.app ⊤) r)) =
        Y.presheaf.germ ⊤ y hy (f.appTop r)
      rw [TopCat.Presheaf.germ_res_apply]
      rfl
    obtain ⟨W, hxW, iU, iV, heq⟩ := Y.presheaf.germ_eq y hy hy _ _ hgerm
    exact ⟨W, hxW, iU.le, (Subsingleton.elim iU iV) ▸ heq⟩
  rw [h1, constRingHom_apply, constRingHom_apply]
  exact DFunLike.congr_fun (congrArg (fun φ : Γ((Spec (CommRingCat.of ℂ)), ⊤) ⟶ Γ(Y, ⊤) =>
      ConcreteCategory.hom φ) (Scheme.Hom.comp_appTop f g).symm)
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).hom a)

/-- An isomorphism of invertible sheaves is determined by its values on a family
of global sections whose nonvanishing loci cover the scheme. -/
theorem iso_eq_of_forall_app_eq_of_cover {X : Scheme.{0}} {ι : Type} (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (e e' : M ≅ N)
    (s : ι → Γ(M, ⊤))
    (hcover : ⨆ i, M.nonvanishingLocus (s i) = ⊤)
    (h : ∀ i, e.hom.app ⊤ (s i) = e'.hom.app ⊤ (s i)) : e = e' := by
  apply Iso.ext
  ext U t
  have hgerm : ∀ x (hx : x ∈ U), N.presheaf.germ U x hx (e.hom.app U t) =
      N.presheaf.germ U x hx (e'.hom.app U t) := by
    intro x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover ▸ TopologicalSpace.Opens.mem_top x)
    have hspan : Submodule.span (X.presheaf.stalk x)
        {M.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (s i)} = ⊤ :=
      (M.mem_nonvanishingLocus_iff_of_mem (TopologicalSpace.Opens.mem_top x)).mp hi
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (show U ≤ ⊤ from le_top)) x hx (s i)] at hspan
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (show M.presheaf.germ U x hx t ∈ Submodule.span (X.presheaf.stalk x)
        {M.presheaf.germ U x hx
          (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s i))} by
        rw [hspan]; exact Submodule.mem_top)
    have hnat : ∀ φ : M ⟶ N, φ.app U
          (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s i)) =
        N.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (φ.app ⊤ (s i)) :=
      fun φ => PresheafOfModules.naturality_apply φ.val
        (homOfLE (show U ≤ ⊤ from le_top)).op (s i)
    calc (N.presheaf.germ U x hx) (e.hom.app U t)
        = e.hom.stalkₗ x (M.presheaf.germ U x hx t) :=
          (Scheme.Modules.Hom.stalkₗ_germ e.hom U x hx t).symm
      _ = r • e.hom.stalkₗ x
            (M.presheaf.germ U x hx
              (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s i))) := by
          rw [← hr]; exact map_smul _ _ _
      _ = r • (N.presheaf.germ U x hx)
            (N.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (e.hom.app ⊤ (s i))) := by
          rw [Scheme.Modules.Hom.stalkₗ_germ, hnat]
      _ = r • (N.presheaf.germ U x hx)
            (N.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (e'.hom.app ⊤ (s i))) := by
          rw [h i]
      _ = e'.hom.stalkₗ x (M.presheaf.germ U x hx t) := by
          rw [← hr, map_smul, Scheme.Modules.Hom.stalkₗ_germ, hnat]
      _ = (N.presheaf.germ U x hx) (e'.hom.app U t) :=
          Scheme.Modules.Hom.stalkₗ_germ e'.hom U x hx t
  apply Stacks.Topology.sheafOfModules_eq_of_locally_eq
  intro x hx
  obtain ⟨W, hxW, iU, iV, heq⟩ := N.presheaf.germ_eq x hx hx (e.hom.app U t)
    (e'.hom.app U t) (hgerm x hx)
  exact ⟨W, hxW, iU.le, (Subsingleton.elim iU iV) ▸ heq⟩

/-- Generalized transport of an isomorphism between two pullbacks along `θ`,
applied independently on each side. -/
def pullbackIsoOfCompGen {A B C : Scheme.{0}} (θ : A ⟶ B)
    {f1 f2 : B ⟶ C} {g1 g2 : A ⟶ C}
    (h1 : θ ≫ f1 = g1) (h2 : θ ≫ f2 = g2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    (Scheme.Modules.pullback g1).obj X ≅ (Scheme.Modules.pullback g2).obj Y :=
  ((Scheme.Modules.pullbackCongr h1).app X).symm ≪≫
    ((Scheme.Modules.pullbackComp θ f1).app X).symm ≪≫
    (Scheme.Modules.pullback θ).mapIso e ≪≫
    (Scheme.Modules.pullbackComp θ f2).app Y ≪≫
    (Scheme.Modules.pullbackCongr h2).app Y

/-- Underlying morphism of `pullbackIsoOfCompGen`. -/
theorem pullbackIsoOfCompGen_hom {A B C : Scheme.{0}} (θ : A ⟶ B)
    {f1 f2 : B ⟶ C} {g1 g2 : A ⟶ C}
    (h1 : θ ≫ f1 = g1) (h2 : θ ≫ f2 = g2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    (pullbackIsoOfCompGen θ h1 h2 e).hom =
      (Scheme.Modules.pullbackCongr h1).inv.app X ≫
        (Scheme.Modules.pullbackComp θ f1).inv.app X ≫
        (Scheme.Modules.pullback θ).map e.hom ≫
        (Scheme.Modules.pullbackComp θ f2).hom.app Y ≫
        (Scheme.Modules.pullbackCongr h2).hom.app Y := by
  simp [pullbackIsoOfCompGen]

/-- Action of `pullbackIsoOfCompGen` on pulled-back global sections. -/
theorem pullbackSections_pullbackIsoOfCompGen {A B C : Scheme.{0}} (θ : A ⟶ B)
    {f1 f2 : B ⟶ C} {g1 g2 : A ⟶ C}
    (h1 : θ ≫ f1 = g1) (h2 : θ ≫ f2 = g2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y)
    (s : Γ((Scheme.Modules.pullback f1).obj X, ⊤)) :
    (pullbackIsoOfCompGen θ h1 h2 e).hom.app ⊤
        (((Scheme.Modules.pullbackCongr h1).hom.app X).app ⊤
          (((Scheme.Modules.pullbackComp θ f1).hom.app X).app ⊤
            (θ.pullbackSections ((Scheme.Modules.pullback f1).obj X) ⊤ s))) =
      (((Scheme.Modules.pullbackCongr h2).hom.app Y).app ⊤
        (((Scheme.Modules.pullbackComp θ f2).hom.app Y).app ⊤
          (θ.pullbackSections ((Scheme.Modules.pullback f2).obj Y) ⊤ (e.hom.app ⊤ s)))) := by
  have hnat := Scheme.Hom.pullbackSections_naturality θ ((Scheme.Modules.pullback f1).obj X)
    ⊤ e.hom s
  simp only [Scheme.Hom.preimage_top] at hnat
  have happinv : ∀ {X' : Scheme.{0}} {M' N' : X'.Modules} (I : M' ≅ N') {U : X'.Opens}
      (y : Γ(M', U)), I.inv.app U (I.hom.app U y) = y := by
    intro X' M' N' I U y
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
    simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [pullbackIsoOfCompGen_hom]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  show ((Scheme.Modules.pullbackCongr h2).app Y).hom.app ⊤
      (((Scheme.Modules.pullbackComp θ f2).app Y).hom.app ⊤
        (((Scheme.Modules.pullback θ).map e.hom).app ⊤
          (((Scheme.Modules.pullbackComp θ f1).app X).inv.app ⊤
            (((Scheme.Modules.pullbackCongr h1).app X).inv.app ⊤
              (((Scheme.Modules.pullbackCongr h1).app X).hom.app ⊤
                (((Scheme.Modules.pullbackComp θ f1).app X).hom.app ⊤
                  (θ.pullbackSections ((Scheme.Modules.pullback f1).obj X) ⊤ s))))))) =
    ((Scheme.Modules.pullbackCongr h2).app Y).hom.app ⊤
      (((Scheme.Modules.pullbackComp θ f2).app Y).hom.app ⊤
        (θ.pullbackSections ((Scheme.Modules.pullback f2).obj Y) ⊤ (e.hom.app ⊤ s)))
  have hcompcancel : ((Scheme.Modules.pullbackComp θ f1).app X).inv.app ⊤
      (((Scheme.Modules.pullbackComp θ f1).app X).hom.app ⊤
        (θ.pullbackSections ((Scheme.Modules.pullback f1).obj X) ⊤ s)) =
      θ.pullbackSections ((Scheme.Modules.pullback f1).obj X) ⊤ s :=
    happinv _ _
  rw [happinv, hcompcancel]
  exact congrArg (fun w => ((Scheme.Modules.pullbackCongr h2).app Y).hom.app ⊤
    (((Scheme.Modules.pullbackComp θ f2).app Y).hom.app ⊤ w)) hnat

/-- Composition law for `pullbackIsoOfCompGen`. -/
theorem pullbackIsoOfCompGen_comp {A B Z C : Scheme.{0}}
    (θ₁ : A ⟶ B) (θ₂ : Z ⟶ A)
    {f1 f2 : B ⟶ C} {g1 g2 : A ⟶ C} {g3 g4 : Z ⟶ C}
    (hg1 : θ₁ ≫ f1 = g1) (hg2 : θ₁ ≫ f2 = g2)
    (h1 : θ₂ ≫ g1 = g3) (h2 : θ₂ ≫ g2 = g4) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    pullbackIsoOfCompGen θ₂ h1 h2 (pullbackIsoOfCompGen θ₁ hg1 hg2 e) =
      pullbackIsoOfCompGen (θ₂ ≫ θ₁)
        (by rw [Category.assoc, hg1]; exact h1) (by rw [Category.assoc, hg2]; exact h2) e := by
  have h13 : (θ₂ ≫ θ₁) ≫ f1 = g3 := by rw [Category.assoc, hg1]; exact h1
  have h23 : (θ₂ ≫ θ₁) ≫ f2 = g4 := by rw [Category.assoc, hg2]; exact h2
  have hqc : ∀ {A' B' D' C' : Scheme.{0}} (jh : A' ⟶ B') (jg : B' ⟶ D') (p : D' ⟶ C')
      (qB : B' ⟶ C') (hjg : jg ≫ p = qB) (qA : A' ⟶ C') (hjh : jh ≫ qB = qA)
      (hjhg : (jh ≫ jg) ≫ p = qA) (W : C'.Modules),
      (Scheme.Modules.pullbackComp jh jg).hom.app ((Scheme.Modules.pullback p).obj W) ≫
          (Scheme.Modules.pullbackComp (jh ≫ jg) p).hom.app W ≫
          (Scheme.Modules.pullbackCongr hjhg).hom.app W =
        (Scheme.Modules.pullback jh).map
            ((Scheme.Modules.pullbackComp jg p).hom.app W ≫
              (Scheme.Modules.pullbackCongr hjg).hom.app W) ≫
          (Scheme.Modules.pullbackComp jh qB).hom.app W ≫
          (Scheme.Modules.pullbackCongr hjh).hom.app W := by
    intro A' B' D' C' jh jg p qB hjg qA hjh hjhg W
    subst hjg
    subst hjh
    have hassoc := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
      jh jg p W
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
      CategoryTheory.NatTrans.id_app, Category.comp_id]
    exact hassoc.symm
  have hnat : (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullback θ₁).map e.hom) =
      (Scheme.Modules.pullbackComp θ₂ θ₁).hom.app ((Scheme.Modules.pullback f1).obj X) ≫
        (Scheme.Modules.pullback (θ₂ ≫ θ₁)).map e.hom ≫
        (Scheme.Modules.pullbackComp θ₂ θ₁).inv.app ((Scheme.Modules.pullback f2).obj Y) := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp θ₂ θ₁).hom.app
        ((Scheme.Modules.pullback f2).obj Y))).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Iso.hom_inv_id, Category.comp_id]
    have hnat1 := CategoryTheory.NatIso.naturality_1 (Scheme.Modules.pullbackComp θ₂ θ₁) e.hom
    simp only [Functor.comp_map] at hnat1
    rw [← hnat1]
    simp [Category.assoc]
  have chunkL : (Scheme.Modules.pullbackCongr h1).inv.app X ≫
      (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
      (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
      (Scheme.Modules.pullback θ₂).map
        ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X) ≫
      (Scheme.Modules.pullbackComp θ₂ θ₁).hom.app
        ((Scheme.Modules.pullback f1).obj X) =
    (Scheme.Modules.pullbackCongr h13).inv.app X ≫
      (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).inv.app X := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).hom.app X)).mp
    apply (cancel_mono ((Scheme.Modules.pullbackCongr h13).hom.app X)).mp
    simp only [Category.assoc]
    rw [hqc θ₂ θ₁ f1 g1 hg1 g3 h1 h13 X]
    calc (Scheme.Modules.pullbackCongr h1).inv.app X ≫
          (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
          (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
          (Scheme.Modules.pullback θ₂).map
            ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X) ≫
          (Scheme.Modules.pullback θ₂).map
            ((Scheme.Modules.pullbackComp θ₁ f1).hom.app X ≫
              (Scheme.Modules.pullbackCongr hg1).hom.app X) ≫
          (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
          (Scheme.Modules.pullbackCongr h1).hom.app X
        = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
            ((Scheme.Modules.pullback θ₂).map
              ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X) ≫
              (Scheme.Modules.pullback θ₂).map
                ((Scheme.Modules.pullbackComp θ₁ f1).hom.app X ≫
                  (Scheme.Modules.pullbackCongr hg1).hom.app X)) ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
            (Scheme.Modules.pullback θ₂).map
              ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X ≫
                (Scheme.Modules.pullbackComp θ₁ f1).hom.app X ≫
                (Scheme.Modules.pullbackCongr hg1).hom.app X) ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          rw [← Functor.map_comp]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
            (Scheme.Modules.pullback θ₂).map
              ((Scheme.Modules.pullbackCongr hg1).hom.app X) ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          have hmap : (Scheme.Modules.pullback θ₂).map
                ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X ≫
                  (Scheme.Modules.pullbackComp θ₁ f1).hom.app X ≫
                  (Scheme.Modules.pullbackCongr hg1).hom.app X) =
              (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).hom.app X) :=
            congrArg _ (by rw [← Category.assoc]; simp)
          rw [hmap]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            ((Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
              (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).hom.app X)) ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            (Scheme.Modules.pullback θ₂).map
              ((Scheme.Modules.pullbackCongr hg1).inv.app X ≫
                (Scheme.Modules.pullbackCongr hg1).hom.app X) ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          rw [← Functor.map_comp]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
            (Scheme.Modules.pullbackComp θ₂ g1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          have hmap : (Scheme.Modules.pullback θ₂).map
                ((Scheme.Modules.pullbackCongr hg1).inv.app X ≫
                  (Scheme.Modules.pullbackCongr hg1).hom.app X) =
              𝟙 _ := by simp
          simp [hmap]
      _ = (Scheme.Modules.pullbackCongr h1).inv.app X ≫
            (Scheme.Modules.pullbackCongr h1).hom.app X := by
          rw [← Category.assoc ((Scheme.Modules.pullbackComp θ₂ g1).inv.app X)
            ((Scheme.Modules.pullbackComp θ₂ g1).hom.app X)
            ((Scheme.Modules.pullbackCongr h1).hom.app X),
            Iso.inv_hom_id_app, Category.id_comp]
      _ = (Scheme.Modules.pullbackCongr h13).inv.app X ≫
            (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).inv.app X ≫
            (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).hom.app X ≫
            (Scheme.Modules.pullbackCongr h13).hom.app X := by
          rw [← Category.assoc ((Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).inv.app X)
            ((Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).hom.app X)
            ((Scheme.Modules.pullbackCongr h13).hom.app X)]
          simp only [Iso.inv_hom_id_app, Category.id_comp]
  have chunkM : (Scheme.Modules.pullbackComp θ₂ θ₁).inv.app
        ((Scheme.Modules.pullback f2).obj Y) ≫
      (Scheme.Modules.pullback θ₂).map
        ((Scheme.Modules.pullbackComp θ₁ f2).hom.app Y) ≫
      (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg2).hom.app Y) ≫
      (Scheme.Modules.pullbackComp θ₂ g2).hom.app Y ≫
      (Scheme.Modules.pullbackCongr h2).hom.app Y =
    (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).hom.app Y ≫
      (Scheme.Modules.pullbackCongr h23).hom.app Y := by
    have hisoM : (Scheme.Modules.pullbackComp θ₂ θ₁).app
          ((Scheme.Modules.pullback f2).obj Y) ≪≫
          (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).app Y ≪≫
          (Scheme.Modules.pullbackCongr h23).app Y =
        (Scheme.Modules.pullback θ₂).mapIso
          ((Scheme.Modules.pullbackComp θ₁ f2).app Y ≪≫
            (Scheme.Modules.pullbackCongr hg2).app Y) ≪≫
          (Scheme.Modules.pullbackComp θ₂ g2).app Y ≪≫
          (Scheme.Modules.pullbackCongr h2).app Y := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      exact hqc θ₂ θ₁ f2 g2 hg2 g4 h2 h23 Y
    have hchunkMIso : ((Scheme.Modules.pullbackComp θ₂ θ₁).app
          ((Scheme.Modules.pullback f2).obj Y)).symm ≪≫
        (Scheme.Modules.pullback θ₂).mapIso
          ((Scheme.Modules.pullbackComp θ₁ f2).app Y ≪≫
            (Scheme.Modules.pullbackCongr hg2).app Y) ≪≫
          (Scheme.Modules.pullbackComp θ₂ g2).app Y ≪≫
          (Scheme.Modules.pullbackCongr h2).app Y =
      (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).app Y ≪≫
        (Scheme.Modules.pullbackCongr h23).app Y := by
      calc ((Scheme.Modules.pullbackComp θ₂ θ₁).app
              ((Scheme.Modules.pullback f2).obj Y)).symm ≪≫
            (Scheme.Modules.pullback θ₂).mapIso
              ((Scheme.Modules.pullbackComp θ₁ f2).app Y ≪≫
                (Scheme.Modules.pullbackCongr hg2).app Y) ≪≫
              (Scheme.Modules.pullbackComp θ₂ g2).app Y ≪≫
              (Scheme.Modules.pullbackCongr h2).app Y
          = ((Scheme.Modules.pullbackComp θ₂ θ₁).app
              ((Scheme.Modules.pullback f2).obj Y)).symm ≪≫
            ((Scheme.Modules.pullback θ₂).mapIso
              ((Scheme.Modules.pullbackComp θ₁ f2).app Y ≪≫
                (Scheme.Modules.pullbackCongr hg2).app Y) ≪≫
              ((Scheme.Modules.pullbackComp θ₂ g2).app Y ≪≫
                (Scheme.Modules.pullbackCongr h2).app Y)) := rfl
        _ = ((Scheme.Modules.pullbackComp θ₂ θ₁).app
              ((Scheme.Modules.pullback f2).obj Y)).symm ≪≫
            ((Scheme.Modules.pullbackComp θ₂ θ₁).app
              ((Scheme.Modules.pullback f2).obj Y) ≪≫
              ((Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).app Y ≪≫
                (Scheme.Modules.pullbackCongr h23).app Y)) := by
            rw [← hisoM]
        _ = (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).app Y ≪≫
              (Scheme.Modules.pullbackCongr h23).app Y := by
            simp [Category.assoc]
    have hchunk := congrArg Iso.hom hchunkMIso
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp] at hchunk
    exact hchunk
  apply Iso.ext
  rw [pullbackIsoOfCompGen_hom, pullbackIsoOfCompGen_hom, pullbackIsoOfCompGen_hom]
  simp only [Functor.map_comp]
  rw [hnat]
  refine Eq.trans (b := ((Scheme.Modules.pullbackCongr h1).inv.app X ≫
      (Scheme.Modules.pullbackComp θ₂ g1).inv.app X ≫
      (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg1).inv.app X) ≫
      (Scheme.Modules.pullback θ₂).map
        ((Scheme.Modules.pullbackComp θ₁ f1).inv.app X) ≫
      (Scheme.Modules.pullbackComp θ₂ θ₁).hom.app
        ((Scheme.Modules.pullback f1).obj X)) ≫
      (Scheme.Modules.pullback (θ₂ ≫ θ₁)).map e.hom ≫
      ((Scheme.Modules.pullbackComp θ₂ θ₁).inv.app
        ((Scheme.Modules.pullback f2).obj Y) ≫
      (Scheme.Modules.pullback θ₂).map
        ((Scheme.Modules.pullbackComp θ₁ f2).hom.app Y) ≫
      (Scheme.Modules.pullback θ₂).map ((Scheme.Modules.pullbackCongr hg2).hom.app Y) ≫
      (Scheme.Modules.pullbackComp θ₂ g2).hom.app Y ≫
      (Scheme.Modules.pullbackCongr h2).hom.app Y)) ?_ ?_
  · simp only [Category.assoc]
  refine Eq.trans (b := ((Scheme.Modules.pullbackCongr h13).inv.app X ≫
      (Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f1).inv.app X) ≫
      (Scheme.Modules.pullback (θ₂ ≫ θ₁)).map e.hom ≫
      ((Scheme.Modules.pullbackComp (θ₂ ≫ θ₁) f2).hom.app Y ≫
        (Scheme.Modules.pullbackCongr h23).hom.app Y)) ?_ ?_
  · rw [chunkL, chunkM]
  · simp only [Category.assoc]

/-- Right unitality of `pullbackComp` combined with `pullbackCongr`. -/
theorem pullbackComp_id_hom_app_congr {B' C' : Scheme.{0}} (p : B' ⟶ C')
    (hj : (𝟙 B') ≫ p = p) (W : C'.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 B') p).hom.app W ≫
        (Scheme.Modules.pullbackCongr hj).hom.app W =
      (Scheme.Modules.pullbackId B').hom.app ((Scheme.Modules.pullback p).obj W) := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 B') p).inv.app W)).1
  simpa only [Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackCongr, eqToIso.hom,
    eqToHom_app, eqToHom_refl] using
    (Scheme.Modules.pseudofunctor_right_unitality_app p W).symm

/-- Transporting along the identity morphism leaves an isomorphism unchanged. -/
theorem pullbackIsoOfCompGen_id {A C : Scheme.{0}} {f1 f2 : A ⟶ C}
    (h1 : (𝟙 A) ≫ f1 = f1) (h2 : (𝟙 A) ≫ f2 = f2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    pullbackIsoOfCompGen (𝟙 A) h1 h2 e = e := by
  have hid1 : (Scheme.Modules.pullbackComp (𝟙 A) f1).app X ≪≫
        (Scheme.Modules.pullbackCongr h1).app X =
      (Scheme.Modules.pullbackId A).app ((Scheme.Modules.pullback f1).obj X) :=
    Iso.ext (pullbackComp_id_hom_app_congr f1 h1 X)
  have hid2 : (Scheme.Modules.pullbackComp (𝟙 A) f2).app Y ≪≫
        (Scheme.Modules.pullbackCongr h2).app Y =
      (Scheme.Modules.pullbackId A).app ((Scheme.Modules.pullback f2).obj Y) :=
    Iso.ext (pullbackComp_id_hom_app_congr f2 h2 Y)
  apply Iso.ext
  rw [pullbackIsoOfCompGen_hom]
  have hc1 : (Scheme.Modules.pullbackCongr h1).inv.app X ≫
      (Scheme.Modules.pullbackComp (𝟙 A) f1).inv.app X =
    ((Scheme.Modules.pullbackId A).app ((Scheme.Modules.pullback f1).obj X)).inv := by
    have h := congrArg Iso.inv hid1
    simpa only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv] using h
  have hc2 : (Scheme.Modules.pullbackComp (𝟙 A) f2).hom.app Y ≫
      (Scheme.Modules.pullbackCongr h2).hom.app Y =
    ((Scheme.Modules.pullbackId A).app ((Scheme.Modules.pullback f2).obj Y)).hom := by
    have h := congrArg Iso.hom hid2
    simpa only [Iso.trans_hom, Iso.app_hom] using h
  have hc1a : ∀ {Z : A.Modules} (t : ((Scheme.Modules.pullback (𝟙 A)).obj
        ((Scheme.Modules.pullback f1).obj X)) ⟶ Z),
      (Scheme.Modules.pullbackCongr h1).inv.app X ≫
        ((Scheme.Modules.pullbackComp (𝟙 A) f1).inv.app X ≫ t) =
      ((Scheme.Modules.pullbackId A).app ((Scheme.Modules.pullback f1).obj X)).inv ≫ t :=
    fun t => by rw [← Category.assoc, hc1]
  simp only [Category.assoc, hc1a, hc2, Category.comp_id]
  simp

/-- Symmetry of `pullbackIsoOfCompGen`. -/
theorem pullbackIsoOfCompGen_symm {A B C : Scheme.{0}} (θ : A ⟶ B)
    {f1 f2 : B ⟶ C} {g1 g2 : A ⟶ C}
    (h1 : θ ≫ f1 = g1) (h2 : θ ≫ f2 = g2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    pullbackIsoOfCompGen (f1 := f2) (f2 := f1) (g1 := g2) (g2 := g1) θ h2 h1 e.symm =
      (pullbackIsoOfCompGen θ h1 h2 e).symm := by
  apply Iso.ext
  simp [pullbackIsoOfCompGen]

/-- Transporting the identity isomorphism gives the identity isomorphism. -/
theorem pullbackIsoOfCompGen_refl {A B C : Scheme.{0}} (θ : A ⟶ B)
    {f : B ⟶ C} {g : A ⟶ C}
    (h : θ ≫ f = g) {X : C.Modules} :
    pullbackIsoOfCompGen θ h h (Iso.refl ((Scheme.Modules.pullback f).obj X)) =
      Iso.refl ((Scheme.Modules.pullback g).obj X) := by
  apply Iso.ext
  simp [pullbackIsoOfCompGen_hom]

/-- Transporting along a morphism equal to the identity leaves an isomorphism unchanged. -/
theorem pullbackIsoOfCompGen_congr_id {A C : Scheme.{0}} {θ : A ⟶ A} (hθ : θ = 𝟙 A)
    {f1 f2 : A ⟶ C} (h1 : θ ≫ f1 = f1) (h2 : θ ≫ f2 = f2) {X Y : C.Modules}
    (e : (Scheme.Modules.pullback f1).obj X ≅ (Scheme.Modules.pullback f2).obj Y) :
    pullbackIsoOfCompGen θ h1 h2 e = e := by
  subst hθ
  exact pullbackIsoOfCompGen_id h1 h2 e

/-- A homogeneous linear polynomial is the sum of its coordinate monomials. -/
theorem homogeneousSubmodule_one_eq_sum_X (r : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1) :
    p = ∑ k : Fin (r + 1), (p.val.coeff (Finsupp.single k 1)) •
      (⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1) := by
  classical
  have hdeg1 : ∀ m : Fin (r + 1) →₀ ℕ, m.degree = 1 → ∃ k, m = Finsupp.single k 1 := by
    intro m hm
    have hsum : ∑ i, m i = 1 := by
      have h := hm
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum] at h
      simpa using h
    obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hsum
    refine ⟨k, ?_⟩
    have hk1 : m k = 1 := by
      have hle : m k ≤ ∑ i, m i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    apply Finsupp.ext
    intro i
    by_cases hik : i = k
    · subst hik; simp [hk1]
    · have hle : m i ≤ ∑ j ∈ Finset.univ.erase k, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _)
          (by simp [Finset.mem_erase, hik])
      have hsumk : ∑ j ∈ Finset.univ.erase k, m j = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => m i) (Finset.mem_univ k)
        omega
      have hi0 : m i = 0 := by omega
      simp [hi0, hik]
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : ∃ k, m = Finsupp.single k 1
  · obtain ⟨k, rfl⟩ := hm
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_X, Finset.sum_ite_eq, Finset.mem_univ,
      Finsupp.single_eq_single_iff]
  · have hdeg : m.degree ≠ 1 := fun h => hm (hdeg1 m h)
    have hz : p.val.coeff m = 0 := p.property.coeff_eq_zero hdeg
    have hm' : ∀ k, Finsupp.single k 1 ≠ m := fun k hk => hm ⟨k, hk.symm⟩
    simp [hz, MvPolynomial.coeff_sum, MvPolynomial.coeff_X, hm']

/-- The linear form section `t i` expanded in coordinate sections. -/
theorem toTwistingSheaf_eq_sum_coord (r : ℕ)
    (t : Module.Basis (Fin (r + 1)) ℂ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1))
    (i : Fin (r + 1)) :
    Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) rfl ⊤ (t i) =
      ∑ k, (constRingHom (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ))
        (((t i).val).coeff (Finsupp.single k 1))) • Proj.polynomialCoordinateSection ⊤ k := by
  conv_lhs => rw [homogeneousSubmodule_one_eq_sum_X r (t i)]
  simp only [Proj.polynomialCoordinateSection_def, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, constRingHom_apply]

/-- A coordinate section expanded in the linear form sections of a basis `t`. -/
theorem polynomialCoordinateSection_eq_sum_toTwisting (r : ℕ)
    (t : Module.Basis (Fin (r + 1)) ℂ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1))
    (k : Fin (r + 1)) :
    Proj.polynomialCoordinateSection ⊤ k =
      ∑ i, (constRingHom (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ))
        (t.repr ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩ i)) •
        Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) rfl ⊤ (t i) := by
  have hX : (⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1) =
      ∑ i, (t.repr ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩ i) • t i :=
    (t.sum_repr _).symm
  conv_lhs => rw [Proj.polynomialCoordinateSection_def, hX]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, constRingHom_apply]

/-- An isomorphism of invertible sheaves preserves the zero-scheme ideal of a global section. -/
theorem sectionZeroSchemeIdeal_apply_iso {X : Scheme.{0}} (M N : InvertibleSheaf X)
    (e : M.obj ≅ N.obj) (s : Γ(M.obj, ⊤)) :
    HodgeAtoms.sectionZeroSchemeIdeal X N.obj (e.hom.app ⊤ s) =
      HodgeAtoms.sectionZeroSchemeIdeal X M.obj s := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [sectionZeroSchemeIdeal_ideal, sectionZeroSchemeIdeal_ideal]
  congr 1
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (ConcreteCategory.hom (e.hom.val.app (op U.1))), ?_⟩
    have hnat : e.hom.app U.1
        (M.obj.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s) =
        N.obj.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (e.hom.app ⊤ s) :=
      PresheafOfModules.naturality_apply e.hom.val
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op s
    exact congrArg φ hnat
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (ConcreteCategory.hom (e.inv.val.app (op U.1))), ?_⟩
    have h1 : e.inv.app ⊤ (e.hom.app ⊤ s) = s := by
      have h2 : (e.hom ≫ e.inv).app ⊤ s = s := by
        rw [e.hom_inv_id]
        simp
      rw [Scheme.Modules.Hom.comp_app] at h2
      exact h2
    have hnat : e.inv.val.app (op U.1)
        (N.obj.val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
          (e.hom.val.app (op ⊤) s)) =
        M.obj.val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s := by
      have h1' : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s := h1
      rw [PresheafOfModules.naturality_apply e.inv.val
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op (e.hom.val.app (op ⊤) s), h1']
    exact congrArg φ hnat

/-- A closed immersion whose kernel is the inverse image of `j.ker` is the pullback of `j`. -/
theorem exists_isPullback_of_ker_eq_comap {Z U R X : Scheme.{0}} (a : Z ⟶ U) [IsClosedImmersion a]
    (f : U ⟶ X) (j : R ⟶ X) [IsClosedImmersion j] (h : a.ker = j.ker.comap f) :
    ∃ b, IsPullback a b f j := by
  have hk : (pullback.fst f j).ker = a.ker :=
    (Stacks.Divisors.ker_eq_comap_of_isPullback (IsPullback.of_hasPullback f j)).trans h.symm
  let l : Z ⟶ pullback f j := IsClosedImmersion.lift (pullback.fst f j) a hk.le
  have hl : l ≫ pullback.fst f j = a := IsClosedImmersion.lift_fac _ _ _
  have : IsIso l := IsClosedImmersion.isIso_of_ker_eq a (pullback.fst f j) l hl hk.symm
  exact ⟨l ≫ pullback.snd f j, (IsPullback.of_hasPullback f j).of_iso (asIso l).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← hl]) (by simp) (by simp) (by simp)⟩

/-- A finite product of marking kernel ideals on a pointed prestable family is effective Cartier. -/
theorem effectiveCartier_prod_marking_ker {S : Scheme.{0}} {m d : ℕ}
    (P : PointedPrestableFamily S m) (q : Fin d → Fin m) :
    (∏ j : Fin d, (P.marking (q j)).ker).IsEffectiveCartier :=
  TauCeti.isEffectiveCartier_prod (fun j _ =>
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id (P.marking (q j))
      (P.marking_comp_toBase _) P.toBase.smoothLocus (P.range_marking_subset_smoothLocus _))

end HodgeAtoms.Stack
