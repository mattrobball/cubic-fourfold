module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.analytic_linearization_fixed_scalar
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.pullback_sections_le_delta_tmul
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.EtaleResidueFieldComparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- Dual-pairing part of `divisorRestrictionSpecial_section_hypothesis`: from the
dual frame at `y` through the pairing evaluation, assuming the ideal-frame evaluation
`hevalb` at scalar `1`. -/
private theorem divisorRestrictionSpecial_section_hypothesis_dual
    {Wbl : Over S} (a q : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left)
    (Linv : TauCeti.AlgebraicGeometry.InvertibleSheaf Wbl.left)
    (ψi : (Scheme.Modules.pullback a).obj Linv.obj ≅ (Scheme.Modules.pullback q).obj Linv.obj)
    (ψd : (Scheme.Modules.pullback a).obj Linv.dual.obj ≅
      (Scheme.Modules.pullback q).obj Linv.dual.obj)
    (dualAt : ∀ b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left,
      (Scheme.Modules.pullback b).obj Linv.dual.obj ⟶
        ((ihom ((Scheme.Modules.pullback b).obj Linv.obj)).obj
          (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)))
    (hdual : ψd.hom ≫ dualAt q = dualAt a ≫ (MonoidalClosed.pre ψi.inv).app
      (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))
    (hdualAt : ∀ b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left, dualAt b =
      (Scheme.Modules.pullback b).map
        (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv)) ≫
      ((Scheme.Modules.pullback b).ihomComparison Linv.obj).app (𝟙_ Wbl.left.Modules) ≫
      (ihom ((Scheme.Modules.pullback b).obj Linv.obj)).map
        (Scheme.Modules.pullbackObjUnitIso b).hom)
    (y : ComplexPoint Wbl) (z : ComplexPoint ((Grp.X T) ⊗ Wbl))
    (Vf : Wbl.left.Opens) (e : Γ(Linv.obj, Vf))
    (he_locus : Linv.obj.nonvanishingLocus e = Vf) (hyVf : y.underlying ∈ Vf)
    (Ub : ((Grp.X T) ⊗ Wbl).left.Opens) (hUb : Ub = q ⁻¹ᵁ Vf ⊓ a ⁻¹ᵁ Vf)
    (b : Γ(((Grp.X T) ⊗ Wbl).left, Ub))
    (hb : b • q.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_left) e =
      ψi.hom.app Ub (a.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_right) e))
    (hzUb : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Ub)
    (hevalb : (Scheme.Modules.pullbackObjUnitIso z.left).hom.app ⊤
      (z.left.pullbackSectionsLE (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules) Ub ⊤ hzUb b) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ))
    (hyq : z.left ≫ q = y.left) (hya : z.left ≫ a = y.left)
    (frames : TauCeti.SheafOfModules.LocalTrivializations Linv.dual.obj)
    (i j : frames.I) (hidx : i = j)
    (hi : i = (topologicalLineBundleOnPoints Wbl Linv.dual.obj frames).indexAt y)
    (U : ((Grp.X T) ⊗ Wbl).left.Opens)
    (source : Γ((Scheme.Modules.pullback q).obj Linv.dual.obj, U))
    (target : Γ((Scheme.Modules.pullback a).obj Linv.dual.obj, U))
    (hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U)
    (hU : U = q ⁻¹ᵁ frames.X i ⊓ a ⁻¹ᵁ frames.X j)
    (htarget : target = a.pullbackSectionsLE Linv.dual.obj (frames.X j) U
      (hU.le.trans inf_le_right)
      (Scheme.Modules.trivializationGenerator Linv.dual.obj (frames.iso j)))
    (hsource : source = q.pullbackSectionsLE Linv.dual.obj (frames.X i) U
      (hU.le.trans inf_le_left)
      (Scheme.Modules.trivializationGenerator Linv.dual.obj (frames.iso i))) :
    z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj Linv.dual.obj) U ⊤ hz
        (ψd.hom.app U target) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ)) •
        z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj Linv.dual.obj) U ⊤ hz
          source := by
  let core := topologicalLineBundleOnPoints Wbl Linv.dual.obj frames
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wbl.left Linv.obj :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wbl.left Linv.obj)
  have hPB : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (Uo : X.Opens) (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ Uo)
      (s : Γ(𝟙_ X.Modules, Uo)),
      (Scheme.Modules.pullbackObjUnitIso f).hom.app W
        (f.pullbackSectionsLE (𝟙_ X.Modules) Uo W hW s) = f.appLE Uo W hW s := by
    intro Z X f Uo W hW s
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hn := PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso f).hom.val
      (homOfLE hW).op (f.pullbackSections (𝟙_ X.Modules) Uo s)
    erw [hn]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f Uo s
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    erw [hε]
    rfl
  -- Composition of `appLE` maps.
  have happLE_appLE : ∀ {Z Y X : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (Uo : X.Opens)
      (V' : Y.Opens) (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ Uo) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, Uo)),
      f.appLE V' W e₂ (g.appLE Uo V' e₁ s) =
        (f ≫ g).appLE Uo W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s :=
    fun f g Uo V' W e₁ e₂ s =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.appLE_comp_appLE f g Uo V' W e₁ e₂)) s
  -- `appLE` along equal morphisms.
  have happLE_eq_of_eq : ∀ {Z X : Scheme.{0}} {f g : Z ⟶ X} (h : f = g) (Uo : X.Opens)
      (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ Uo) (e₂ : V ≤ g ⁻¹ᵁ Uo) (s : Γ(X, Uo)),
      f.appLE Uo V e₁ s = g.appLE Uo V e₂ s := by
    intro Z X f g h Uo V e₁ e₂ s
    subst h
    rfl
  have hpointLeft : ∀ {Y : Over S} (w : ComplexPoint Y) {O : Y.left.Opens},
      w.underlying ∈ O → (⊤ : (S).Opens) ≤ w.left ⁻¹ᵁ O := by
    intro Y w O hw p _
    have hp : p = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ p _
    subst hp
    exact hw
  -- Dual frame at `y`, its scalar `bstar`, common open `V0`, and restricted laws.
  obtain ⟨Vdf, tdfr, hyVdf⟩ := Scheme.Modules.exists_mem_trivialization Linv.dual.obj y.underlying
  let eStar : Γ(Linv.dual.obj, Vdf) := Scheme.Modules.trivializationGenerator Linv.dual.obj tdfr
  have heStar_locus : Linv.dual.obj.nonvanishingLocus eStar = Vdf :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tdfr
  let V0 : Wbl.left.Opens := Vf ⊓ Vdf
  let e0 : Γ(Linv.obj, V0) := Linv.obj.presheaf.map (homOfLE inf_le_left).op e
  let e0Star : Γ(Linv.dual.obj, V0) := Linv.dual.obj.presheaf.map (homOfLE inf_le_right).op eStar
  have he0_locus : V0 ≤ Linv.obj.nonvanishingLocus e0 := by
    rw [Scheme.Modules.nonvanishingLocus_map, he_locus]
    intro p hp
    exact ⟨hp, hp.1⟩
  have he0Star_locus : V0 ≤ Linv.dual.obj.nonvanishingLocus e0Star := by
    rw [Scheme.Modules.nonvanishingLocus_map, heStar_locus]
    intro p hp
    exact ⟨hp, hp.2⟩
  have hyV0 : y.underlying ∈ V0 := ⟨hyVf, hyVdf⟩
  let Ud : ((Grp.X T) ⊗ Wbl).left.Opens := q ⁻¹ᵁ Vdf ⊓ a ⁻¹ᵁ Vdf
  have hqeStar_locus : Ud ≤ ((Scheme.Modules.pullback q).obj Linv.dual.obj).nonvanishingLocus
      (q.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_left eStar) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, heStar_locus]
    exact le_inf le_rfl inf_le_left
  obtain ⟨bstar, hbstar⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hqeStar_locus
    (ψd.hom.app Ud (a.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_right eStar))
  let U2 : ((Grp.X T) ⊗ Wbl).left.Opens := q ⁻¹ᵁ V0 ⊓ a ⁻¹ᵁ V0
  have hU2Ub : U2 ≤ Ub := by
    rw [hUb]
    exact inf_le_inf (Scheme.Hom.preimage_mono q inf_le_left)
      (Scheme.Hom.preimage_mono a inf_le_left)
  have hU2Ud : U2 ≤ Ud :=
    inf_le_inf (Scheme.Hom.preimage_mono q inf_le_right) (Scheme.Hom.preimage_mono a inf_le_right)
  let b2 : Γ(((Grp.X T) ⊗ Wbl).left, U2) :=
    ((Grp.X T) ⊗ Wbl).left.presheaf.map (homOfLE hU2Ub).op b
  let bstar2 : Γ(((Grp.X T) ⊗ Wbl).left, U2) :=
    ((Grp.X T) ⊗ Wbl).left.presheaf.map (homOfLE hU2Ud).op bstar
  have hψilaw2 : ψi.hom.app U2 (a.pullbackSectionsLE Linv.obj V0 U2 inf_le_right e0) =
      b2 • q.pullbackSectionsLE Linv.obj V0 U2 inf_le_left e0 := by
    unfold e0
    rw [Scheme.Hom.pullbackSectionsLE_map a Linv.obj Vf U2
        (inf_le_right.trans (Scheme.Hom.preimage_mono a inf_le_left)) (homOfLE inf_le_left)
        inf_le_right,
      Scheme.Hom.pullbackSectionsLE_map q Linv.obj Vf U2
        (inf_le_left.trans (Scheme.Hom.preimage_mono q inf_le_left)) (homOfLE inf_le_left)
        inf_le_left]
    have hb' : b • q.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_left) e =
        ψi.hom.app Ub (a.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_right) e) := hb
    have hmapψ : ((Scheme.Modules.pullback q).obj Linv.obj).presheaf.map (homOfLE hU2Ub).op
          (ψi.hom.app Ub (a.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_right) e)) =
        ψi.hom.app U2 (a.pullbackSectionsLE Linv.obj Vf U2
          (inf_le_right.trans (Scheme.Hom.preimage_mono a inf_le_left)) e) :=
      (Scheme.Modules.Hom.naturality_apply ψi.hom (homOfLE hU2Ub)
        (a.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_right) e)).symm.trans
        (congrArg (ψi.hom.app U2) (Scheme.Hom.presheaf_map_pullbackSectionsLE a Linv.obj Vf Ub
          (hUb.le.trans inf_le_right) (homOfLE hU2Ub) e))
    have hmapq : ((Scheme.Modules.pullback q).obj Linv.obj).presheaf.map (homOfLE hU2Ub).op
          (b • q.pullbackSectionsLE Linv.obj Vf Ub (hUb.le.trans inf_le_left) e) =
        b2 • q.pullbackSectionsLE Linv.obj Vf U2
          (inf_le_left.trans (Scheme.Hom.preimage_mono q inf_le_left)) e :=
      (PresheafOfModules.map_smul _ _ _ _).trans
        (congrArg _ (Scheme.Hom.presheaf_map_pullbackSectionsLE q Linv.obj Vf Ub (hUb.le.trans inf_le_left)
          (homOfLE hU2Ub) e))
    exact hmapψ.symm.trans ((congrArg _ hb').symm.trans hmapq)
  have hψdlaw2 : ψd.hom.app U2 (a.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_right e0Star) =
      bstar2 • q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star := by
    unfold e0Star
    rw [Scheme.Hom.pullbackSectionsLE_map a Linv.dual.obj Vdf U2
        (inf_le_right.trans (Scheme.Hom.preimage_mono a inf_le_right)) (homOfLE inf_le_right)
        inf_le_right,
      Scheme.Hom.pullbackSectionsLE_map q Linv.dual.obj Vdf U2
        (inf_le_left.trans (Scheme.Hom.preimage_mono q inf_le_right)) (homOfLE inf_le_right)
        inf_le_left]
    have hbstar' : bstar • q.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_left eStar =
        ψd.hom.app Ud (a.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_right eStar) := hbstar
    have hmapψ : ((Scheme.Modules.pullback q).obj Linv.dual.obj).presheaf.map (homOfLE hU2Ud).op
          (ψd.hom.app Ud (a.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_right eStar)) =
        ψd.hom.app U2 (a.pullbackSectionsLE Linv.dual.obj Vdf U2
          (inf_le_right.trans (Scheme.Hom.preimage_mono a inf_le_right)) eStar) :=
      (Scheme.Modules.Hom.naturality_apply ψd.hom (homOfLE hU2Ud)
        (a.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_right eStar)).symm.trans
        (congrArg (ψd.hom.app U2) (Scheme.Hom.presheaf_map_pullbackSectionsLE a Linv.dual.obj Vdf Ud
          inf_le_right (homOfLE hU2Ud) eStar))
    have hmapq : ((Scheme.Modules.pullback q).obj Linv.dual.obj).presheaf.map (homOfLE hU2Ud).op
          (bstar • q.pullbackSectionsLE Linv.dual.obj Vdf Ud inf_le_left eStar) =
        bstar2 • q.pullbackSectionsLE Linv.dual.obj Vdf U2
          (inf_le_left.trans (Scheme.Hom.preimage_mono q inf_le_right)) eStar :=
      (PresheafOfModules.map_smul _ _ _ _).trans
        (congrArg _ (Scheme.Hom.presheaf_map_pullbackSectionsLE q Linv.dual.obj Vdf Ud inf_le_left
          (homOfLE hU2Ud) eStar))
    exact hmapψ.symm.trans ((congrArg _ hbstar').symm.trans hmapq)
  -- Pairing through the dual comparison.
  let pairW : Γ(Linv.dual.obj, V0) → Γ(Linv.obj, V0) → Γ(𝟙_ Wbl.left.Modules, V0) :=
    fun α β => ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)).app V0
      (AlgebraicGeometry.Scheme.Modules.tmulRight Linv.obj
        ((eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
          Linv)).app V0 α) β)
  let u : Γ(𝟙_ Wbl.left.Modules, V0) := pairW e0Star e0
  let pairTW : ∀ (b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left) {U2' : ((Grp.X T) ⊗ Wbl).left.Opens},
      Γ((Scheme.Modules.pullback b).obj Linv.dual.obj, U2') →
      Γ((Scheme.Modules.pullback b).obj Linv.obj, U2') →
      Γ(𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules, U2') :=
    fun b {U2'} σ τ => ((ihom.ev ((Scheme.Modules.pullback b).obj Linv.obj)).app (𝟙_ _)).app U2'
      (AlgebraicGeometry.Scheme.Modules.tmulRight _ ((dualAt b).app U2' σ) τ)
  -- Tensor-hom on pure tensors via the sections functor.
  have htens : ∀ {Y : Scheme} {F G F' G' : Y.Modules} (φ : F ⟶ F') (ψ : G ⟶ G')
      {Uo : Y.Opens} (e : Γ(G, Uo)) (t : Γ(F, Uo)),
      (φ ⊗ₘ ψ).app Uo (Scheme.Modules.tmulRight F e t) =
        Scheme.Modules.tmulRight F' (ψ.app Uo e) (φ.app Uo t) := by
    intro Y F G F' G' φ ψ Uo e t
    have h := congrArg (fun θ => θ.hom (t ⊗ₜ e))
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor Uo) φ ψ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      Scheme.Modules.sectionsFunctor_map_hom_apply] at h
    rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
    exact h.symm
  -- Pairings as morphism sections: on `Wbl` and after pullback along `b`.
  have pairW_eq : ∀ (α : Γ(Linv.dual.obj, V0)) (β : Γ(Linv.obj, V0)),
      pairW α β =
        ((Linv.obj ◁ eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            Linv)) ≫
          (ihom.ev Linv.obj).app (SheafOfModules.unit Wbl.left.ringCatSheaf)).app V0
          (Scheme.Modules.tmulRight Linv.obj α β) := by
    intro α β
    exact congrArg (((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)).app V0)
      (Scheme.Modules.whiskerLeft_app_tmulRight Linv.obj
        (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
          Linv)) α β).symm
  have pairTW_eq : ∀ (b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left)
      {U2' : ((Grp.X T) ⊗ Wbl).left.Opens}
      (σ : Γ((Scheme.Modules.pullback b).obj Linv.dual.obj, U2'))
      (τ : Γ((Scheme.Modules.pullback b).obj Linv.obj, U2')),
      pairTW b σ τ =
        (((Scheme.Modules.pullback b).obj Linv.obj ◁ dualAt b) ≫
          (ihom.ev ((Scheme.Modules.pullback b).obj Linv.obj)).app
            (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)).app U2'
          (Scheme.Modules.tmulRight ((Scheme.Modules.pullback b).obj Linv.obj) σ τ) := by
    intro b U2' σ τ
    exact congrArg (((ihom.ev ((Scheme.Modules.pullback b).obj Linv.obj)).app
          (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)).app U2')
      (Scheme.Modules.whiskerLeft_app_tmulRight ((Scheme.Modules.pullback b).obj Linv.obj)
        (dualAt b) σ τ).symm
  -- The pullback pairing through `dualAt` is `μ` then the pulled-back pairing.
  have hP : ∀ b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left,
      (((Scheme.Modules.pullback b).obj Linv.obj ◁ dualAt b) ≫
          (ihom.ev ((Scheme.Modules.pullback b).obj Linv.obj)).app
            (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) =
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj ≫
          (Scheme.Modules.pullback b).map
            ((Linv.obj ◁ eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                Linv)) ≫
              (ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso b).hom := by
    intro b
    have hsplit : ((Scheme.Modules.pullback b).obj Linv.obj ◁ dualAt b) =
        ((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
          (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            Linv))) ≫
        (((Scheme.Modules.pullback b).obj Linv.obj ◁
          ((Scheme.Modules.pullback b).ihomComparison Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
          ((Scheme.Modules.pullback b).obj Linv.obj ◁ (ihom ((Scheme.Modules.pullback b).obj Linv.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom)) := by
      rw [hdualAt b]
      exact (MonoidalCategory.whiskerLeft_comp _ _ _).trans
        (congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _))
    rw [hsplit]
    simp only [Category.assoc, ihom.ev_naturality]
    nth_rewrite 2 [← Category.assoc]
    calc ((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              Linv))) ≫
          ((((Scheme.Modules.pullback b).obj Linv.obj ◁
              ((Scheme.Modules.pullback b).ihomComparison Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
            (ihom.ev ((Scheme.Modules.pullback b).obj Linv.obj)).app
              ((Scheme.Modules.pullback b).obj (𝟙_ Wbl.left.Modules))) ≫
            (Scheme.Modules.pullbackObjUnitIso b).hom)
        = (((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
            (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
              Linv))) ≫
          ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj
              ((ihom Linv.obj).obj (𝟙_ Wbl.left.Modules)) ≫
            (Scheme.Modules.pullback b).map ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules))) ≫
            (Scheme.Modules.pullbackObjUnitIso b).hom)) :=
        congrArg _ (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso b).hom)
          (CategoryTheory.Functor.ihomComparison_ev (Scheme.Modules.pullback b) Linv.obj
            (𝟙_ Wbl.left.Modules)))
      _ = Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj ≫
          (Scheme.Modules.pullback b).map
            ((Linv.obj ◁ eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                Linv)) ≫
              (ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
            (Scheme.Modules.pullbackObjUnitIso b).hom := by
        exact ((Category.assoc ((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
              (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                Linv)))
            (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj
              ((ihom Linv.obj).obj (𝟙_ Wbl.left.Modules)))
            ((Scheme.Modules.pullback b).map ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
              (Scheme.Modules.pullbackObjUnitIso b).hom)).symm.trans
          ((congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso b).hom)
              (Category.assoc ((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
                (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                  Linv)))
                (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj
                  ((ihom Linv.obj).obj (𝟙_ Wbl.left.Modules)))
                ((Scheme.Modules.pullback b).map ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules))))).trans
            ((Category.assoc (((Scheme.Modules.pullback b).obj Linv.obj ◁ (Scheme.Modules.pullback b).map
                (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                  Linv))) ≫
                Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj
                  ((ihom Linv.obj).obj (𝟙_ Wbl.left.Modules)))
              ((Scheme.Modules.pullback b).map ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)))
              (Scheme.Modules.pullbackObjUnitIso b).hom).trans
              ((congrArg (· ≫ ((Scheme.Modules.pullback b).map
                    ((ihom.ev Linv.obj).app (𝟙_ Wbl.left.Modules)) ≫
                  (Scheme.Modules.pullbackObjUnitIso b).hom))
                  (CategoryTheory.Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.pullback b) Linv.obj
                    (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                      Linv)))).trans
                ((Category.assoc _ _ _).trans
                  (congrArg _ ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso b).hom)
                      (CategoryTheory.Functor.map_comp _ _ _).symm))))))))
  -- `μ` of the pullback functor on pulled-back pure tensors.
  have hμtmul : ∀ (b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left)
      (hb : U2 ≤ b ⁻¹ᵁ V0),
      (Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj).app U2
          (Scheme.Modules.tmulRight ((Scheme.Modules.pullback b).obj Linv.obj)
            (b.pullbackSectionsLE Linv.dual.obj V0 U2 hb e0Star)
            (b.pullbackSectionsLE Linv.obj V0 U2 hb e0)) =
        b.pullbackSectionsLE (Linv.obj ⊗ Linv.dual.obj) V0 U2 hb
          (Scheme.Modules.tmulRight Linv.obj e0Star e0) := by
    intro b hb
    apply (ConcreteCategory.bijective_of_isIso
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj).app U2)).injective
    have h1 : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj).app U2
          ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) Linv.obj Linv.dual.obj).app U2
            (Scheme.Modules.tmulRight ((Scheme.Modules.pullback b).obj Linv.obj)
              (b.pullbackSectionsLE Linv.dual.obj V0 U2 hb e0Star)
              (b.pullbackSectionsLE Linv.obj V0 U2 hb e0))) =
        Scheme.Modules.tmulRight ((Scheme.Modules.pullback b).obj Linv.obj)
          (b.pullbackSectionsLE Linv.dual.obj V0 U2 hb e0Star)
          (b.pullbackSectionsLE Linv.obj V0 U2 hb e0) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        CategoryTheory.Functor.Monoidal.μ_δ, Scheme.Modules.Hom.id_app]
      rfl
    rw [h1]
    have h2 := pullbackSectionsLE_delta_tmul b Linv.obj Linv.dual.obj V0 U2 hb e0 e0Star
    simp only [← Scheme.Modules.tmulRight_apply] at h2
    exact h2.symm
  have hpair_pullback : ∀ (b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left)
      (hb : U2 ≤ b ⁻¹ᵁ V0),
      pairTW b (b.pullbackSectionsLE Linv.dual.obj V0 U2 hb e0Star)
          (b.pullbackSectionsLE Linv.obj V0 U2 hb e0) =
        (Scheme.Modules.pullbackObjUnitIso b).hom.app U2
          (b.pullbackSectionsLE (𝟙_ Wbl.left.Modules) V0 U2 hb u) := by
    intro b hb
    rw [pairTW_eq, hP b]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hμtmul b hb,
      Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    congr 1
    exact (pairW_eq e0Star e0).symm
  -- Preservation of the pairing by the ideal and divisor isos, from `divisorLinearization_dual`.
  have hmorph : (ψi.hom ⊗ₘ ψd.hom) ≫
        (((Scheme.Modules.pullback q).obj Linv.obj ◁ dualAt q) ≫
          (ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app
            (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) =
      (((Scheme.Modules.pullback a).obj Linv.obj ◁ dualAt a) ≫
          (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app
            (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) := by
    calc (ψi.hom ⊗ₘ ψd.hom) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt q) ≫ (ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))
        = ((ψi.hom ▷ ((Scheme.Modules.pullback a).obj Linv.dual.obj)) ≫ (((Scheme.Modules.pullback q).obj Linv.obj) ◁ ψd.hom)) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt q) ≫ (ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) := by
          rw [MonoidalCategory.tensorHom_def]
      _ = (ψi.hom ▷ ((Scheme.Modules.pullback a).obj Linv.dual.obj)) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ ψd.hom) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt q) ≫ (ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) := by
          rw [Category.assoc]
      _ = (ψi.hom ▷ ((Scheme.Modules.pullback a).obj Linv.dual.obj)) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt a) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ ((MonoidalClosed.pre ψi.inv).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) ≫ (ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hdual,
            MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (ψi.hom ▷ ((Scheme.Modules.pullback a).obj Linv.dual.obj)) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt a) ≫ ((ψi.inv ▷ ((ihom ((Scheme.Modules.pullback a).obj Linv.obj)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) :=
          congrArg (fun x => (ψi.hom ▷ ((Scheme.Modules.pullback a).obj Linv.dual.obj)) ≫ ((((Scheme.Modules.pullback q).obj Linv.obj) ◁ dualAt a) ≫ x))
            (MonoidalClosed.id_tensor_pre_app_comp_ev ψi.inv (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))
      _ = ((((Scheme.Modules.pullback a).obj Linv.obj) ◁ dualAt a) ≫ ((ψi.hom ▷ ((ihom ((Scheme.Modules.pullback a).obj Linv.obj)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) ≫ (ψi.inv ▷ ((ihom ((Scheme.Modules.pullback a).obj Linv.obj)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))))) ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules) := by
          rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
          exact (congrArg _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      _ = (((Scheme.Modules.pullback a).obj Linv.obj) ◁ dualAt a) ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules) := by
          exact congrArg (fun x => (((Scheme.Modules.pullback a).obj Linv.obj) ◁ dualAt a) ≫ x)
            ((congrArg (· ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))
              (MonoidalCategory.comp_whiskerRight ψi.hom ψi.inv ((ihom ((Scheme.Modules.pullback a).obj Linv.obj)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))).symm).trans
              ((congrArg (· ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))
                (congrArg (· ▷ ((ihom ((Scheme.Modules.pullback a).obj Linv.obj)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules))) (Iso.hom_inv_id ψi))).trans
                ((congrArg (· ≫ (ihom.ev ((Scheme.Modules.pullback a).obj Linv.obj)).app (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) (MonoidalCategory.id_whiskerRight _ _)).trans
                  (Category.id_comp _))))
  have hpair_pres : pairTW q
        (ψd.hom.app U2 (a.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_right e0Star))
        (ψi.hom.app U2 (a.pullbackSectionsLE Linv.obj V0 U2 inf_le_right e0)) =
      pairTW a (a.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_right e0Star)
        (a.pullbackSectionsLE Linv.obj V0 U2 inf_le_right e0) := by
    rw [pairTW_eq, pairTW_eq, ← htens, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, hmorph]
  have hu_locus : y.underlying ∈ (𝟙_ Wbl.left.Modules).nonvanishingLocus u := by
    let PWiso := tensorIso (Iso.refl Linv.obj)
          (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
            Linv)) ≪≫
        TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf
          Linv ≪≫ Iso.refl _
    have hu_eq : u = PWiso.hom.app V0 (Scheme.Modules.tmulRight Linv.obj e0Star e0) := by
      have hPW : PWiso.hom = (Linv.obj ◁ (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv))) ≫ ((ihom.ev Linv.obj).app (SheafOfModules.unit Wbl.left.ringCatSheaf)) :=
        (Iso.trans_hom _ _).trans
          ((congrArg (fun x => (tensorIso (Iso.refl Linv.obj) (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv))).hom ≫ x) (Iso.trans_hom _ _)).trans
            ((congrArg (fun x => x ≫ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf Linv).hom ≫ (Iso.refl _).hom))
              (MonoidalCategory.tensorIso_hom (Iso.refl Linv.obj)
                (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                  Linv)))).trans
              ((congrArg (fun x => ((Iso.refl Linv.obj).hom ⊗ₘ (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv))) ≫ (x ≫ (Iso.refl _).hom))
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf_hom
                  Linv)).trans
                ((congrArg (fun x => ((Iso.refl Linv.obj).hom ⊗ₘ (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv))) ≫ (((ihom.ev Linv.obj).app (SheafOfModules.unit Wbl.left.ringCatSheaf)) ≫ x)) (Iso.refl_hom _)).trans
                  ((congrArg (fun x => ((Iso.refl Linv.obj).hom ⊗ₘ (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv))) ≫ x) (Category.comp_id ((ihom.ev Linv.obj).app (SheafOfModules.unit Wbl.left.ringCatSheaf)))).trans
                    (congrArg (fun x => x ≫ ((ihom.ev Linv.obj).app (SheafOfModules.unit Wbl.left.ringCatSheaf)))
                      (MonoidalCategory.id_tensorHom Linv.obj (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj Linv)))))))))
      unfold u
      rw [pairW_eq, hPW]
    rw [hu_eq, Scheme.Modules.nonvanishingLocus_hom_app,
      Scheme.Modules.nonvanishingLocus_tmulRight]
    exact ⟨he0_locus hyV0, he0Star_locus hyV0⟩
  have hyu_ne : y.left.appLE V0 ⊤ (hpointLeft y hyV0) u ≠ 0 := by
    have hgerm : IsUnit (Wbl.left.presheaf.germ V0 y.underlying hyV0 u) := by
      have hloc : y.underlying ∈ Wbl.left.basicOpen (u : Γ(Wbl.left, V0)) :=
        (Scheme.Modules.nonvanishingLocus_unit (u : Γ(Wbl.left, V0))).symm ▸ hu_locus
      exact (Wbl.left.mem_basicOpen (u : Γ(Wbl.left, V0)) y.underlying hyV0).mp hloc
    intro hzero
    have hΓ : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (y.left.appLE V0 ⊤ (hpointLeft y hyV0) u) = 0 := by
      rw [hzero]
      exact map_zero _
    have hΓ2 := Stacks.AlgebraicGeometry.Scheme.ΓSpecIso_appLE_eq_stalkClosedPointTo y.left V0 hyV0
      (hpointLeft y hyV0) u
    exact (hgerm.map (Scheme.stalkClosedPointTo y.left).hom).ne_zero (hΓ2.symm.trans hΓ)
  have hpair_eq : (bstar2 * b2) * q.appLE V0 U2 inf_le_left u =
      a.appLE V0 U2 inf_le_right u := by
    have h1 := hpair_pres
    rw [hψdlaw2, hψilaw2] at h1
    have hsmul : pairTW q (bstar2 • q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star)
        (b2 • q.pullbackSectionsLE Linv.obj V0 U2 inf_le_left e0) =
        (bstar2 * b2) • pairTW q (q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star)
          (q.pullbackSectionsLE Linv.obj V0 U2 inf_le_left e0) := by
      show ((ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ _)).app U2
            (AlgebraicGeometry.Scheme.Modules.tmulRight _
              ((dualAt q).app U2 (bstar2 • q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star))
              (b2 • q.pullbackSectionsLE Linv.obj V0 U2 inf_le_left e0)) =
          (bstar2 * b2) • ((ihom.ev ((Scheme.Modules.pullback q).obj Linv.obj)).app (𝟙_ _)).app U2
            (AlgebraicGeometry.Scheme.Modules.tmulRight _
              ((dualAt q).app U2 (q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star))
              (q.pullbackSectionsLE Linv.obj V0 U2 inf_le_left e0))
      simp only [Scheme.Modules.Hom.app_smul,
        AlgebraicGeometry.Scheme.Modules.tmulRight_smul, map_smul, smul_smul,
        mul_comm b2 bstar2]
    rw [hsmul, hpair_pullback q inf_le_left, hpair_pullback a inf_le_right] at h1
    rw [← hPB q V0 U2 inf_le_left u, ← hPB a V0 U2 inf_le_right u]
    exact h1
  -- Evaluate the pairing equation at `z`.
  have hzU2 : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U2 := by
    apply hpointLeft
    refine ⟨?_, ?_⟩
    · show q z.underlying ∈ V0
      have h1 : q z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hyq) (IsLocalRing.closedPoint ℂ)
      rw [h1]; exact hyV0
    · show a z.underlying ∈ V0
      have h2 : a z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hya) (IsLocalRing.closedPoint ℂ)
      rw [h2]; exact hyV0
  have hzUd : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Ud := by
    apply hpointLeft
    refine ⟨?_, ?_⟩
    · show q z.underlying ∈ Vdf
      have h1 : q z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hyq) (IsLocalRing.closedPoint ℂ)
      rw [h1]; exact hyVdf
    · show a z.underlying ∈ Vdf
      have h2 : a z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hya) (IsLocalRing.closedPoint ℂ)
      rw [h2]; exact hyVdf
  have hzb_val : z.left.appLE Ub ⊤ hzUb b =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by
    rw [← hPB z.left Ub ⊤ hzUb b]
    exact hevalb
  have hzb2_val : z.left.appLE U2 ⊤ hzU2 b2 =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.map_appLE (f := z.left) (U := U2) (U' := Ub) hzU2 (homOfLE hU2Ub).op)) b
    exact h.trans hzb_val
  have hbstar2_val : z.left.appLE U2 ⊤ hzU2 bstar2 =
      z.left.appLE Ud ⊤ hzUd bstar :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.map_appLE (f := z.left) (U := U2) (U' := Ud) hzU2 (homOfLE hU2Ud).op)) bstar
  have hpair_eval : (z.left.appLE Ud ⊤ hzUd bstar * z.left.appLE Ub ⊤ hzUb b) *
        y.left.appLE V0 ⊤ (hpointLeft y hyV0) u =
      y.left.appLE V0 ⊤ (hpointLeft y hyV0) u := by
    have h := congrArg (z.left.appLE U2 ⊤ hzU2) hpair_eq
    have hq2 : z.left.appLE U2 ⊤ hzU2 (q.appLE V0 U2 inf_le_left u) =
        y.left.appLE V0 ⊤ (hpointLeft y hyV0) u :=
      (happLE_appLE z.left q V0 U2 ⊤ inf_le_left hzU2 u).trans
        (happLE_eq_of_eq hyq V0 ⊤ _ _ u)
    have ha2 : z.left.appLE U2 ⊤ hzU2 (a.appLE V0 U2 inf_le_right u) =
        y.left.appLE V0 ⊤ (hpointLeft y hyV0) u :=
      (happLE_appLE z.left a V0 U2 ⊤ inf_le_right hzU2 u).trans
        (happLE_eq_of_eq hya V0 ⊤ _ _ u)
    simp only [map_mul] at h
    rw [hq2, ha2, hbstar2_val, hzb2_val, ← hzb_val] at h
    exact h
  have hbstar_val : z.left.appLE Ud ⊤ hzUd bstar =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by
    have hhom := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom hpair_eval
    simp only [map_mul] at hhom
    have hzb1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (z.left.appLE Ub ⊤ hzUb b) = 1 := by
      rw [hzb_val]
      exact Iso.hom_inv_id_apply _ 1
    rw [hzb1, mul_one] at hhom
    have hyu_ne' : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (y.left.appLE V0 ⊤ (hpointLeft y hyV0) u) ≠ 0 :=
      (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).not.mpr hyu_ne
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (z.left.appLE Ud ⊤ hzUd bstar) = 1 :=
      mul_left_cancel₀ hyu_ne' (by linear_combination hhom)
    calc z.left.appLE Ud ⊤ hzUd bstar
        = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
              (z.left.appLE Ud ⊤ hzUd bstar)) :=
          (Iso.inv_hom_id_apply _ _).symm
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by rw [h1]
  -- Frame evaluation at the goal frames.
  have hyi : y.underlying ∈ frames.X i := by
    have h := core.mem_baseSet_at y
    rw [show core.indexAt y = i from hi.symm] at h
    exact h
  subst hidx
  let W0 : Wbl.left.Opens := frames.X i ⊓ V0
  let eStarW0 : Γ(Linv.dual.obj, W0) :=
    Linv.dual.obj.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op eStar
  have heStarW0_locus : W0 ≤ Linv.dual.obj.nonvanishingLocus eStarW0 := by
    rw [Scheme.Modules.nonvanishingLocus_map, heStar_locus]
    intro p hp
    exact ⟨hp, hp.2.2⟩
  have hyW0 : y.underlying ∈ W0 := ⟨hyi, hyV0⟩
  let genW0 : Γ(Linv.dual.obj, W0) :=
    Linv.dual.obj.presheaf.map (homOfLE inf_le_left).op
      (Scheme.Modules.trivializationGenerator Linv.dual.obj (frames.iso i))
  obtain ⟨d, hd⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus heStarW0_locus genW0
  have hd' : d • eStarW0 = genW0 := hd
  let U' : ((Grp.X T) ⊗ Wbl).left.Opens := q ⁻¹ᵁ W0 ⊓ a ⁻¹ᵁ W0
  have hUgoal : U' ≤ U := by
    rw [hU]
    exact inf_le_inf (Scheme.Hom.preimage_mono q inf_le_left)
      (Scheme.Hom.preimage_mono a inf_le_left)
  have hU2' : U' ≤ U2 :=
    inf_le_inf (Scheme.Hom.preimage_mono q inf_le_right) (Scheme.Hom.preimage_mono a inf_le_right)
  have hqpb_locus : U' ≤ ((Scheme.Modules.pullback q).obj Linv.dual.obj).nonvanishingLocus
      (q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl (inf_le_left.trans (Scheme.Hom.preimage_mono q heStarW0_locus))
  obtain ⟨bIn, hbIn⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hqpb_locus
    (ψd.hom.app U' (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right eStarW0))
  have hbIn_eq : bIn = ((Grp.X T) ⊗ Wbl).left.presheaf.map (homOfLE hU2').op bstar2 := by
    have hconv : ∀ (g : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left) (hgV : U' ≤ g ⁻¹ᵁ V0)
        (hgW : U' ≤ g ⁻¹ᵁ W0),
        g.pullbackSectionsLE Linv.dual.obj V0 U' hgV e0Star =
          g.pullbackSectionsLE Linv.dual.obj W0 U' hgW eStarW0 := by
      intro g hgV hgW
      exact (Scheme.Hom.pullbackSectionsLE_map g Linv.dual.obj Vdf U'
        (hgV.trans (Scheme.Hom.preimage_mono g inf_le_right)) (homOfLE inf_le_right) hgV
        eStar).trans
        (Scheme.Hom.pullbackSectionsLE_map g Linv.dual.obj Vdf U'
          (hgW.trans (Scheme.Hom.preimage_mono g (inf_le_right.trans inf_le_right)))
          (homOfLE (inf_le_right.trans inf_le_right)) hgW eStar).symm
    have hbIn' : bIn • q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0 =
        ψd.hom.app U' (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right eStarW0) := hbIn
    have hmapψ : ((Scheme.Modules.pullback q).obj Linv.dual.obj).presheaf.map (homOfLE hU2').op
          (ψd.hom.app U2 (a.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_right e0Star)) =
        ψd.hom.app U' (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right eStarW0) :=
      (Scheme.Modules.Hom.naturality_apply ψd.hom (homOfLE hU2')
        (a.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_right e0Star)).symm.trans
        (congrArg (ψd.hom.app U') ((Scheme.Hom.presheaf_map_pullbackSectionsLE a Linv.dual.obj V0 U2
          inf_le_right (homOfLE hU2') e0Star).trans
          (hconv a (inf_le_right.trans (Scheme.Hom.preimage_mono a inf_le_right)) inf_le_right)))
    have hmapq : ((Scheme.Modules.pullback q).obj Linv.dual.obj).presheaf.map (homOfLE hU2').op
          (bstar2 • q.pullbackSectionsLE Linv.dual.obj V0 U2 inf_le_left e0Star) =
        (((Grp.X T) ⊗ Wbl).left.presheaf.map (homOfLE hU2').op bstar2) •
          q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0 :=
      (PresheafOfModules.map_smul _ _ _ _).trans
        (congrArg _ ((Scheme.Hom.presheaf_map_pullbackSectionsLE q Linv.dual.obj V0 U2
          inf_le_left (homOfLE hU2') e0Star).trans
          (hconv q (inf_le_left.trans (Scheme.Hom.preimage_mono q inf_le_right)) inf_le_left)))
    exact Scheme.Modules.injective_smul_of_le_nonvanishingLocus hqpb_locus
      (hbIn'.trans (hmapψ.symm.trans ((congrArg _ hψdlaw2).trans hmapq)))
  have hzU' : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U' := by
    apply hpointLeft
    refine ⟨?_, ?_⟩
    · show q z.underlying ∈ W0
      have h1 : q z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hyq) (IsLocalRing.closedPoint ℂ)
      rw [h1]; exact hyW0
    · show a z.underlying ∈ W0
      have h2 : a z.underlying = y.underlying :=
        congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hya) (IsLocalRing.closedPoint ℂ)
      rw [h2]; exact hyW0
  have hzbstarIn : z.left.appLE U' ⊤ hzU' bIn =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by
    rw [hbIn_eq]
    calc z.left.appLE U' ⊤ hzU'
          (((Grp.X T) ⊗ Wbl).left.presheaf.map (homOfLE hU2').op bstar2)
        = z.left.appLE U2 ⊤ hzU2 bstar2 :=
          RingHom.congr_fun (congrArg CommRingCat.Hom.hom
            (Scheme.Hom.map_appLE (f := z.left) (U := U') (U' := U2) hzU' (homOfLE hU2').op)) _
      _ = z.left.appLE Ud ⊤ hzUd bstar := hbstar2_val
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := hbstar_val
  have hzda : z.left.appLE U' ⊤ hzU'
        (a.appLE W0 U' inf_le_right d) =
      y.left.appLE W0 ⊤ (hpointLeft y hyW0) d :=
    (happLE_appLE z.left a W0 U' ⊤ inf_le_right hzU' d).trans
      (happLE_eq_of_eq hya W0 ⊤ _ _ d)
  have hzdq : z.left.appLE U' ⊤ hzU'
        (q.appLE W0 U' inf_le_left d) =
      y.left.appLE W0 ⊤ (hpointLeft y hyW0) d :=
    (happLE_appLE z.left q W0 U' ⊤ inf_le_left hzU' d).trans
      (happLE_eq_of_eq hyq W0 ⊤ _ _ d)
  haveI : SMulCommClass Γ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left, ⊤)
      Γ(Spec (CommRingCat.of ℂ), ⊤)
      Γ((Scheme.Modules.pullback z.left).obj ((Scheme.Modules.pullback q).obj Linv.dual.obj), ⊤) :=
    inferInstanceAs (SMulCommClass Γ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left, ⊤)
      Γ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left, ⊤)
      Γ((Scheme.Modules.pullback z.left).obj ((Scheme.Modules.pullback q).obj Linv.dual.obj), ⊤))
  calc z.left.pullbackSectionsLE _ U ⊤ hz (ψd.hom.app U target)
      = z.left.pullbackSectionsLE _ U' ⊤ hzU'
          (ψd.hom.app U' (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right genW0)) := by
        rw [htarget]
        rw [← Scheme.Hom.pullbackSectionsLE_map z.left _ U ⊤ hz (homOfLE hUgoal) hzU',
          ← Scheme.Modules.Hom.naturality_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE,
          ← Scheme.Hom.pullbackSectionsLE_map a Linv.dual.obj (frames.X i) U'
            (hUgoal.trans (hU.le.trans inf_le_right)) (homOfLE inf_le_left) inf_le_right]
    _ = z.left.pullbackSectionsLE _ U' ⊤ hzU'
          ((a.appLE W0 U' inf_le_right d) •
            (bIn • q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0)) := by
        have hbIn' : bIn • q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0 =
            ψd.hom.app U' (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right eStarW0) := hbIn
        rw [← hd', map_smulₛₗ (a.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_right) d eStarW0,
          Scheme.Modules.Hom.app_smul, hbIn']
    _ = (y.left.appLE W0 ⊤ (hpointLeft y hyW0) d) •
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ)) •
          z.left.pullbackSectionsLE _ U' ⊤ hzU'
            (q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0) := by
        rw [map_smulₛₗ, map_smulₛₗ, hzda, hzbstarIn]
    _ = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ)) •
          z.left.pullbackSectionsLE _ U ⊤ hz source := by
        rw [hsource]
        rw [← Scheme.Hom.pullbackSectionsLE_map z.left _ U ⊤ hz (homOfLE hUgoal) hzU',
          Scheme.Hom.presheaf_map_pullbackSectionsLE,
          ← Scheme.Hom.pullbackSectionsLE_map q Linv.dual.obj (frames.X i) U'
            (hUgoal.trans (hU.le.trans inf_le_left)) (homOfLE inf_le_left) inf_le_left,
          show Linv.dual.obj.presheaf.map (homOfLE inf_le_left).op
              (Scheme.Modules.trivializationGenerator Linv.dual.obj (frames.iso i)) = genW0 from rfl,
          ← hd',
          map_smulₛₗ (q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left) d eStarW0,
          show z.left.pullbackSectionsLE _ U' ⊤ hzU'
              ((q.appLE W0 U' inf_le_left d) •
                (q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0)) =
            (z.left.appLE U' ⊤ hzU' (q.appLE W0 U' inf_le_left d)) •
              z.left.pullbackSectionsLE _ U' ⊤ hzU'
                (q.pullbackSectionsLE Linv.dual.obj W0 U' inf_le_left eStarW0) from
            map_smulₛₗ (z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj Linv.dual.obj)
              U' ⊤ hzU') _ _, hzdq, smul_comm]


/-- At a point of the special component (fixed by the transported blowup-model
action), the algebraic divisor linearization (dual of the
inclusion-compatible exceptional ideal linearization) satisfies the section
hypothesis of `analyticLinearization_fixed_scalar` at scalar `1`. -/
@[blueprint "HodgeAtoms.divisorRestrictionSpecial_section_hypothesis"]
theorem divisorRestrictionSpecial_section_hypothesis
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : G[X,I]) (h : DegenerationHyperplaneClasses g)
    (t : ℂˣ) :
    let Wbl : Over S := Bl[X ⊗ Pline, C[X,I]]
    let actBl : ModObj (Grp.X T) Wbl :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : ModObj (Grp.X T) Wbl := actBl
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let Ldual := g.deformationCartier.toInvertibleSheaf.dual
    let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Ldual.obj
    let core := topologicalLineBundleOnPoints Wbl Ldual.obj frames
    let a := (ModObj.smul (M := Grp.X T) (X := Wbl)).left
    let q := (snd (Grp.X T) Wbl).left
    ∀ (x : ComplexPoint Bl[X,I])
      (hfix : t • Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x),
      let y : ComplexPoint Wbl :=
        Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x
      let y' := t • y
      let tPoint : ComplexPoint (Grp.X T) :=
        toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
      let z : ComplexPoint (Grp.X T ⊗ Wbl) := CartesianMonoidalCategory.lift tPoint y
      let i := core.indexAt y
      let j := core.indexAt y'
      let U := q ⁻¹ᵁ frames.X i ⊓ a ⁻¹ᵁ frames.X j
      let source := q.pullbackSectionsLE Ldual.obj (frames.X i) U inf_le_left
        (Scheme.Modules.trivializationGenerator Ldual.obj (frames.iso i))
      let target := a.pullbackSectionsLE Ldual.obj (frames.X j) U inf_le_right
        (Scheme.Modules.trivializationGenerator Ldual.obj (frames.iso j))
      ∀ hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U,
        z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj Ldual.obj) U ⊤ hz
            ((@CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ actBl _
              h.divisorLinearization).hom.app U target) =
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ)) •
            z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj Ldual.obj) U ⊤ hz
              source := by
  intro Wbl actBl Ldual frames core a q x hfix y y' tPoint z i j U source target hz
  -- The special-component map and the ideal line on `Wbl`.
  let spW : Bl[X,I] ⟶ Wbl := g.special ≫ (masterBlowupIso X I).hom
  let L := g.deformationCartier.toInvertibleSheaf.obj
  let Edata := (C[X,I]).exceptionalDivisor
  let iW : L ⟶ 𝟙_ Wbl.left.Modules :=
    eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ Edata.sheafι
  let ψi : (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback q).obj L :=
    @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ actBl _ h.idealLinearization
  let ψd : (Scheme.Modules.pullback a).obj Ldual.obj ≅ (Scheme.Modules.pullback q).obj Ldual.obj :=
    @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ actBl _ h.divisorLinearization
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wbl.left L :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wbl.left
      g.deformationCartier.toInvertibleSheaf.obj)
  -- Transported pullback of a regular function is the `appLE` ring map.
  have hPB : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (Uo : X.Opens) (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ Uo)
      (s : Γ(𝟙_ X.Modules, Uo)),
      (Scheme.Modules.pullbackObjUnitIso f).hom.app W
        (f.pullbackSectionsLE (𝟙_ X.Modules) Uo W hW s) = f.appLE Uo W hW s := by
    intro Z X f Uo W hW s
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hn := PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso f).hom.val
      (homOfLE hW).op (f.pullbackSections (𝟙_ X.Modules) Uo s)
    erw [hn]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f Uo s
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    erw [hε]
    rfl
  -- Composition of `appLE` maps.
  have happLE_appLE : ∀ {Z Y X : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (Uo : X.Opens)
      (V' : Y.Opens) (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ Uo) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, Uo)),
      f.appLE V' W e₂ (g.appLE Uo V' e₁ s) =
        (f ≫ g).appLE Uo W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s :=
    fun f g Uo V' W e₁ e₂ s =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.appLE_comp_appLE f g Uo V' W e₁ e₂)) s
  -- `appLE` along equal morphisms.
  have happLE_eq_of_eq : ∀ {Z X : Scheme.{0}} {f g : Z ⟶ X} (h : f = g) (Uo : X.Opens)
      (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ Uo) (e₂ : V ≤ g ⁻¹ᵁ Uo) (s : Γ(X, Uo)),
      f.appLE Uo V e₁ s = g.appLE Uo V e₂ s := by
    intro Z X f g h Uo V e₁ e₂ s
    subst h
    rfl
  -- A local frame of the ideal line at `y`, and the scalar `b` of the ideal iso on it.
  obtain ⟨Vf, tfr, hyVf⟩ := Scheme.Modules.exists_mem_trivialization L y.underlying
  let e : Γ(L, Vf) := Scheme.Modules.trivializationGenerator L tfr
  have he_locus : L.nonvanishingLocus e = Vf :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tfr
  let Ub : ((Grp.X T) ⊗ Wbl).left.Opens := q ⁻¹ᵁ Vf ⊓ a ⁻¹ᵁ Vf
  have hqe_locus : Ub ≤ ((Scheme.Modules.pullback q).obj L).nonvanishingLocus
      (q.pullbackSectionsLE L Vf Ub inf_le_left e) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, he_locus]
    exact le_inf le_rfl inf_le_left
  obtain ⟨b, hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hqe_locus
    (ψi.hom.app Ub (a.pullbackSectionsLE L Vf Ub inf_le_right e))
  -- The function law for `f = iW(e)`, from inclusion compatibility of the ideal iso.
  have hincl : ψi.hom ≫ (Scheme.Modules.pullback q).map iW ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map iW ≫ (Scheme.Modules.pullbackObjUnitIso a).hom :=
    h.idealLinearization_inclusion
  have hnatq := Scheme.Hom.pullbackSectionsLE_naturality q L Vf Ub inf_le_left iW e
  have hnatas := Scheme.Hom.pullbackSectionsLE_naturality a L Vf Ub inf_le_right iW e
  have hψq : (((Scheme.Modules.pullback q).map iW ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom).app Ub
      (q.pullbackSectionsLE L Vf Ub inf_le_left e)) =
      (Scheme.Modules.pullbackObjUnitIso q).hom.app Ub
        (q.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ub inf_le_left (iW.app Vf e)) := by
    have hcomp : (((Scheme.Modules.pullback q).map iW ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom).app Ub
        (q.pullbackSectionsLE L Vf Ub inf_le_left e)) =
        (Scheme.Modules.pullbackObjUnitIso q).hom.app Ub
          (((Scheme.Modules.pullback q).map iW).app Ub
            (q.pullbackSectionsLE L Vf Ub inf_le_left e)) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcomp, hnatq]
  have hψa : (((Scheme.Modules.pullback a).map iW ≫
        (Scheme.Modules.pullbackObjUnitIso a).hom).app Ub
      (a.pullbackSectionsLE L Vf Ub inf_le_right e)) =
      (Scheme.Modules.pullbackObjUnitIso a).hom.app Ub
        (a.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ub inf_le_right (iW.app Vf e)) := by
    have hcomp : (((Scheme.Modules.pullback a).map iW ≫
          (Scheme.Modules.pullbackObjUnitIso a).hom).app Ub
        (a.pullbackSectionsLE L Vf Ub inf_le_right e)) =
        (Scheme.Modules.pullbackObjUnitIso a).hom.app Ub
          (((Scheme.Modules.pullback a).map iW).app Ub
            (a.pullbackSectionsLE L Vf Ub inf_le_right e)) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcomp, hnatas]
  have hfunlaw : a.appLE Vf Ub inf_le_right (iW.app Vf e) =
      b * q.appLE Vf Ub inf_le_left (iW.app Vf e) := by
    have hmove : (((Scheme.Modules.pullback q).map iW ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom).app Ub
        (ψi.hom.app Ub (a.pullbackSectionsLE L Vf Ub inf_le_right e))) =
        (((Scheme.Modules.pullback a).map iW ≫
          (Scheme.Modules.pullbackObjUnitIso a).hom).app Ub
        (a.pullbackSectionsLE L Vf Ub inf_le_right e)) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hincl]
    rw [← hPB a Vf Ub inf_le_right (iW.app Vf e), ← hψa, ← hmove, ← hb,
      Scheme.Modules.Hom.app_smul, hψq,
      hPB q Vf Ub inf_le_left (iW.app Vf e)]
    rfl
  -- Scheme-level fixedness of the special component, from `g.fixed_universal`.
  have hfixScheme : ((Grp.X T) ◁ g.special) ≫ g.action.smul =
      snd (Grp.X T) Bl[X,I] ≫ g.special := by
    let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
    haveI : IsClosedImmersion components.left := g.fixed_closed
    haveI : Mono components := Over.mono_of_mono_left components
    let incl : Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr ≫ coprod.inl
    have hincl : incl ≫ components = g.special := by
      simp [incl, components, Category.assoc]
    have hfixed := (g.fixed_universal Bl[X,I] g.special).mpr
      ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
    exact hfixed
  have hspW_def : spW = g.special ≫ (masterBlowupIso X I).hom := rfl
  have hsmul : actBl.smul =
      ((Grp.X T) ◁ (masterBlowupIso X I).inv) ≫ g.action.smul ≫ (masterBlowupIso X I).hom := by
    simp [actBl, ModObj.ofIso_smul]
  let ιOver : Bl[X,I] ⟶ (Grp.X T) ⊗ Wbl :=
    CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) spW
  have hιOver_def : ιOver =
      CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) spW := rfl
  have hιa : ιOver ≫ actBl.smul = spW := by
    have h1 : ιOver ≫ ((Grp.X T) ◁ (masterBlowupIso X I).inv) =
        CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) g.special := by
      rw [hιOver_def, CartesianMonoidalCategory.lift_whiskerLeft]
      congr 1
      simp [hspW_def, Category.assoc]
    have h2 : CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) g.special ≫
        g.action.smul = g.special := by
      have hexp : CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) g.special =
          CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) (𝟙 Bl[X,I]) ≫
            ((Grp.X T) ◁ g.special) := by
        rw [CartesianMonoidalCategory.lift_whiskerLeft]
        simp
      rw [hexp, Category.assoc
          (CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) (𝟙 Bl[X,I]))
          ((Grp.X T) ◁ g.special) g.action.smul, hfixScheme,
        ← Category.assoc
          (CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) (𝟙 Bl[X,I]))
          (snd (Grp.X T) Bl[X,I]) g.special,
        CartesianMonoidalCategory.lift_snd, Category.id_comp]
    calc ιOver ≫ actBl.smul
        = (ιOver ≫ ((Grp.X T) ◁ (masterBlowupIso X I).inv)) ≫ g.action.smul ≫
            (masterBlowupIso X I).hom := by
          rw [hsmul]
          simp only [Category.assoc]
      _ = g.special ≫ (masterBlowupIso X I).hom := by
          rw [h1, ← Category.assoc
            (CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) g.special)
            g.action.smul (masterBlowupIso X I).hom, h2]
      _ = spW := hspW_def.symm
  have hιq : ιOver ≫ snd (Grp.X T) Wbl = spW := by
    rw [hιOver_def]
    exact CartesianMonoidalCategory.lift_snd _ _
  let sl : Bl[X,I].left ⟶ ((Grp.X T) ⊗ Wbl).left := ιOver.left
  have hsl_aL : sl ≫ a = spW.left := congrArg Over.Hom.left hιa
  have hsl_qL : sl ≫ q = spW.left := congrArg Over.Hom.left hιq
  -- An affine open of `Xt` inside the preimage of `Vf`, and regularity of the
  -- pulled-back local equation `gU` of the ordinary exceptional divisor there.
  have hyu : y.underlying = spW.left x.underlying := Point.underlying_map spW x
  have hxW1 : spW.left x.underlying ∈ Vf := hyu ▸ hyVf
  obtain ⟨U0, hU0, hxUa, hUa1⟩ :=
    Bl[X,I].left.isBasis_affineOpens.exists_subset_of_mem_open hxW1
      (spW.left ⁻¹ᵁ Vf).isOpen
  obtain ⟨U0val, hU0val, hUa0⟩ := hU0
  let Ua : Bl[X,I].left.affineOpens := ⟨U0val, hU0val⟩
  subst hUa0
  have hUa1' : Ua.val ≤ spW.left ⁻¹ᵁ Vf := hUa1
  let gU : Γ(Bl[X,I].left, Ua.val) := spW.left.appLE Vf Ua.val hUa1' (iW.app Vf e)
  have hcomap : Edata.comap spW.left = I.exceptionalDivisor := by
    have hspWleft : spW.left = g.special.left ≫ eqToHom (masterBlowup_left X I) := by
      rw [hspW_def, Over.comp_left, masterBlowupIso_hom_left]
    rw [hspWleft]
    exact g.special_exceptional
  have hgU_gen : (Edata.comap spW.left).ideal Ua = Ideal.span {gU} := by
    haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Wbl.left Edata.sheaf := by
      rw [← g.deformationCartier.toInvertibleSheaf_obj]
      infer_instance
    haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Bl[X,I].left
        ((Edata.comap spW.left).sheaf) := by
      rw [hcomap, ← g.ordinaryCartier.toInvertibleSheaf_obj]
      infer_instance
    haveI : IsIso (Edata.pullbackSheafHom spW.left) :=
      Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _
    let ψsp : (Scheme.Modules.pullback spW.left).obj L ⟶ (Edata.comap spW.left).sheaf :=
      (Scheme.Modules.pullback spW.left).map
        (eqToHom g.deformationCartier.toInvertibleSheaf_obj) ≫
        Edata.pullbackSheafHom spW.left
    have hψsp_def : ψsp =
        (Scheme.Modules.pullback spW.left).map
          (eqToHom g.deformationCartier.toInvertibleSheaf_obj) ≫
          Edata.pullbackSheafHom spW.left := rfl
    haveI : IsIso ψsp := IsIso.comp_isIso' (Functor.map_isIso _ _) inferInstance
    have hιe : Edata.sheafι.app Vf
        ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e) = iW.app Vf e := rfl
    have hkey : (Edata.comap spW.left).sheafι.app Ua.val
        (ψsp.app Ua.val (spW.left.pullbackSectionsLE L Vf Ua.val hUa1' e)) = gU := by
      have step1 : ψsp.app Ua.val (spW.left.pullbackSectionsLE L Vf Ua.val hUa1' e) =
          (Edata.pullbackSheafHom spW.left).app Ua.val
            (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1'
              ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e)) := by
        rw [hψsp_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        exact congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality spW.left L Vf Ua.val hUa1'
          (eqToHom g.deformationCartier.toInvertibleSheaf_obj) e)
      rw [step1]
      have step2 : (Edata.comap spW.left).sheafι.app Ua.val
            ((Edata.pullbackSheafHom spW.left).app Ua.val (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) =
          (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val (spW.left.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ua.val hUa1' (iW.app Vf e)) := by
        have s1 : (Edata.comap spW.left).sheafι.app Ua.val
              ((Edata.pullbackSheafHom spW.left).app Ua.val (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) =
            ((Edata.pullbackSheafHom spW.left ≫ (Edata.comap spW.left).sheafι).app Ua.val) (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e)) := rfl
        have s2 : ((Edata.pullbackSheafHom spW.left ≫ (Edata.comap spW.left).sheafι).app Ua.val) (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e)) =
            (((Scheme.Modules.pullback spW.left).map Edata.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso spW.left).hom).app Ua.val) (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e)) := by
          rw [Edata.pullbackSheafHom_sheafι]
        have s3 : (((Scheme.Modules.pullback spW.left).map Edata.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso spW.left).hom).app Ua.val) (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e)) =
            (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val
              (((Scheme.Modules.pullback spW.left).map Edata.sheafι).app Ua.val (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) := rfl
        have s4 : (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val
              (((Scheme.Modules.pullback spW.left).map Edata.sheafι).app Ua.val (spW.left.pullbackSectionsLE Edata.sheaf Vf Ua.val hUa1' ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) =
            (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val (spW.left.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ua.val hUa1' (Edata.sheafι.app Vf ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) :=
          congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality spW.left Edata.sheaf Vf
            Ua.val hUa1' Edata.sheafι
            ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))
        have s5 : (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val (spW.left.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ua.val hUa1' (Edata.sheafι.app Vf ((eqToHom g.deformationCartier.toInvertibleSheaf_obj).app Vf e))) =
            (Scheme.Modules.pullbackObjUnitIso spW.left).hom.app Ua.val (spW.left.pullbackSectionsLE (𝟙_ Wbl.left.Modules) Vf Ua.val hUa1' (iW.app Vf e)) := by
          rw [hιe]
        exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
      rw [step2]
      exact hPB spW.left Vf Ua.val hUa1' (iW.app Vf e)
    have hfsec : iW.app Vf e ∈ Edata.sections Vf := by
      rw [← hιe]
      exact Edata.sheafι_app_mem Vf _
    apply le_antisymm
    · intro s hs
      have hssec : s ∈ (Edata.comap spW.left).sections Ua.val := by
        rw [Scheme.IdealSheafData.sections_eq_ideal]
        exact hs
      let sC := (Edata.comap spW.left).sectionMk s hssec
      have hsC : (Edata.comap spW.left).sheafι.app Ua.val sC = s :=
        Scheme.IdealSheafData.sheafι_app_sectionMk _ _ _
      obtain ⟨σ, hσ⟩ := (ConcreteCategory.bijective_of_isIso (ψsp.app Ua.val)).2 sC
      have hσlocus : Ua.val ≤ ((Scheme.Modules.pullback spW.left).obj L).nonvanishingLocus
          (spW.left.pullbackSectionsLE L Vf Ua.val hUa1' e) := by
        simp only [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, he_locus]
        exact le_inf le_rfl hUa1'
      obtain ⟨c, hc⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hσlocus σ
      have hs_eq : s = c • gU := by
        have h1 : s = (Edata.comap spW.left).sheafι.app Ua.val (ψsp.app Ua.val σ) := by
          rw [hσ, hsC]
        rw [h1, ← hc, Scheme.Modules.Hom.app_smul]
        exact (Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg _ hkey)
      exact Ideal.mem_span_singleton.mpr ⟨c, by rw [hs_eq]; exact mul_comm c gU⟩
    · rw [Ideal.span_le]
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [← Scheme.IdealSheafData.sections_eq_ideal]
      exact Edata.appLE_mem_sections_comap spW.left hUa1' hfsec
  have hgU_ideal : I.exceptionalDivisor.ideal Ua = Ideal.span {gU} := by
    rw [← hcomap]
    exact hgU_gen
  have hgU_reg : IsSMulRegular Γ(Bl[X,I].left, Ua.val) gU :=
    g.ordinaryCartier.isSMulRegular_of_ideal_eq_span_singleton hgU_ideal
  -- Pulling the function law back along the constant-`t` slice kills `b - 1`.
  let W2 : Bl[X,I].left.Opens := sl ⁻¹ᵁ Ub
  have hUaW2 : Ua.val ≤ W2 := by
    intro p hp
    have hpVf : spW.left p ∈ Vf := hUa1 hp
    have hqp : q (sl p) = spW.left p := by
      rw [← Scheme.Hom.comp_apply, hsl_qL]
    have hap : a (sl p) = spW.left p := by
      rw [← Scheme.Hom.comp_apply, hsl_aL]
    refine ⟨?_, ?_⟩
    · show q (sl p) ∈ Vf
      rw [hqp]
      exact hpVf
    · show a (sl p) ∈ Vf
      rw [hap]
      exact hpVf
  have hW2sp : W2 ≤ spW.left ⁻¹ᵁ Vf := by
    intro p hp
    have hqp : q (sl p) = spW.left p := by
      rw [← Scheme.Hom.comp_apply, hsl_qL]
    have hmem : q (sl p) ∈ Vf := hp.1
    rw [hqp] at hmem
    exact hmem
  have hslb : Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
      (sl.appLE Ub W2 le_rfl b) = 1 := by
    have hr1 : Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
        (sl.appLE Ub W2 le_rfl (a.appLE Vf Ub inf_le_right (iW.app Vf e))) = gU := by
      calc Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
            (sl.appLE Ub W2 le_rfl (a.appLE Vf Ub inf_le_right (iW.app Vf e)))
          = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              ((sl ≫ a).appLE Vf W2 _ (iW.app Vf e)) :=
            congrArg _ (happLE_appLE sl a Vf Ub W2 inf_le_right le_rfl (iW.app Vf e))
        _ = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              (spW.left.appLE Vf W2 _ (iW.app Vf e)) :=
            congrArg _ (happLE_eq_of_eq hsl_aL Vf W2 _ _ (iW.app Vf e))
        _ = gU := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.Hom.appLE_map (f := spW.left) hW2sp (homOfLE hUaW2).op)) _
    have hr2 : Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
        (sl.appLE Ub W2 le_rfl (q.appLE Vf Ub inf_le_left (iW.app Vf e))) = gU := by
      calc Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
            (sl.appLE Ub W2 le_rfl (q.appLE Vf Ub inf_le_left (iW.app Vf e)))
          = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              ((sl ≫ q).appLE Vf W2 _ (iW.app Vf e)) :=
            congrArg _ (happLE_appLE sl q Vf Ub W2 inf_le_left le_rfl (iW.app Vf e))
        _ = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              (spW.left.appLE Vf W2 _ (iW.app Vf e)) :=
            congrArg _ (happLE_eq_of_eq hsl_qL Vf W2 _ _ (iW.app Vf e))
        _ = gU := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.Hom.appLE_map (f := spW.left) hW2sp (homOfLE hUaW2).op)) _
    have hEq : gU = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
        (sl.appLE Ub W2 le_rfl b) * gU := by
      calc gU = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              (sl.appLE Ub W2 le_rfl (a.appLE Vf Ub inf_le_right (iW.app Vf e))) :=
            hr1.symm
        _ = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op (sl.appLE Ub W2 le_rfl b) *
              Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
                (sl.appLE Ub W2 le_rfl (q.appLE Vf Ub inf_le_left (iW.app Vf e))) := by
            rw [← map_mul]
            congr 1
            rw [hfunlaw, map_mul]
        _ = Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
              (sl.appLE Ub W2 le_rfl b) * gU := by rw [hr2]
    have hcancel : gU • Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
        (sl.appLE Ub W2 le_rfl b) = gU • (1 : Γ(Bl[X,I].left, Ua.val)) := by
      show gU * Bl[X,I].left.presheaf.map (homOfLE hUaW2).op
          (sl.appLE Ub W2 le_rfl b) = gU * 1
      rw [mul_one, mul_comm]
      exact hEq.symm
    exact hgU_reg hcancel
  -- Point-, evaluation- and fixedness facts at `z = (t, y)`.
  have hpointLeft : ∀ {Y : Over S} (w : ComplexPoint Y) {O : Y.left.Opens},
      w.underlying ∈ O → (⊤ : (S).Opens) ≤ w.left ⁻¹ᵁ O := by
    intro Y w O hw p _
    have hp : p = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ p _
    subst hp
    exact hw
  have hyq : z.left ≫ q = y.left := by
    have hh := congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_snd tPoint y)
    simpa only [Over.comp_left] using hh
  have hya : z.left ≫ a = y.left := by
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    have h1t : tPoint = ClosedPointAction.pointsEquiv.symm.toMonoidHom t := by
      show toUnit (Over.mk (𝟙 S)) ≫ _ = _
      rw [show toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) from toUnit_unique _ _]
      exact Category.id_comp _
    have hfix' := hfix
    rw [MulAction.compHom_smul_def, Hom.smul_def, ← h1t] at hfix'
    exact (Over.comp_left _ _).symm.trans (congrArg CommaMorphism.left hfix')
  have hzUb : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Ub := by
    apply hpointLeft
    have h1 : q z.underlying = y.underlying :=
      congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hyq) (IsLocalRing.closedPoint ℂ)
    have h2 : a z.underlying = y.underlying :=
      congrFun (congrArg (fun f : (S) ⟶ Wbl.left => ⇑f) hya) (IsLocalRing.closedPoint ℂ)
    refine ⟨?_, ?_⟩
    · show q z.underlying ∈ Vf
      rw [h1]
      exact hyVf
    · show a z.underlying ∈ Vf
      rw [h2]
      exact hyVf
  have hpoint : x.left ≫ sl = z.left := by
    have hOver : x ≫ ιOver = z := by
      have hto : x ≫ toUnit Bl[X,I] = toUnit (Over.mk (𝟙 S)) := by simp
      show x ≫ CartesianMonoidalCategory.lift (toUnit Bl[X,I] ≫ tPoint) spW =
        CartesianMonoidalCategory.lift tPoint y
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [← Category.assoc, hto,
          show toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) from toUnit_unique _ _]
        exact Category.id_comp _
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rfl
    exact congrArg Over.Hom.left hOver
  have hevalb : (Scheme.Modules.pullbackObjUnitIso z.left).hom.app ⊤
        (z.left.pullbackSectionsLE (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules) Ub ⊤ hzUb b) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) := by
    rw [hPB z.left Ub ⊤ hzUb b]
    calc z.left.appLE Ub ⊤ hzUb b
        = (x.left ≫ sl).appLE Ub ⊤ (hpoint ▸ hzUb) b :=
          (happLE_eq_of_eq hpoint Ub ⊤ (hpoint ▸ hzUb) hzUb b).symm
      _ = x.left.appLE W2 ⊤ (hpointLeft x (hUaW2 hxUa)) (sl.appLE Ub W2 le_rfl b) :=
          (happLE_appLE x.left sl Ub W2 ⊤ le_rfl (hpointLeft x (hUaW2 hxUa)) b).symm
      _ = x.left.appLE Ua.val ⊤ (hpointLeft x hxUa)
            (Bl[X,I].left.presheaf.map (homOfLE hUaW2).op (sl.appLE Ub W2 le_rfl b)) :=
          (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
            (Scheme.Hom.map_appLE (f := x.left) (U := Ua.val) (U' := W2)
              (hpointLeft x hxUa) (homOfLE hUaW2).op)) _).symm
      _ = x.left.appLE Ua.val ⊤ (hpointLeft x hxUa) 1 := by rw [hslb]
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (1 : ℂ) :=
          (map_one _).trans (map_one _).symm
  let dualAt : ∀ b : ((Grp.X T) ⊗ Wbl).left ⟶ Wbl.left,
      (Scheme.Modules.pullback b).obj Ldual.obj ⟶
        ((ihom ((Scheme.Modules.pullback b).obj L)).obj (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules)) :=
    fun b => (Scheme.Modules.pullback b).map
        (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj g.deformationCartier.toInvertibleSheaf)) ≫
      ((Scheme.Modules.pullback b).ihomComparison L).app (𝟙_ Wbl.left.Modules) ≫
      (ihom ((Scheme.Modules.pullback b).obj L)).map (Scheme.Modules.pullbackObjUnitIso b).hom
  have hdual : ψd.hom ≫ dualAt q = dualAt a ≫ (MonoidalClosed.pre ψi.inv).app
      (𝟙_ ((Grp.X T) ⊗ Wbl).left.Modules) :=
    h.divisorLinearization_dual.symm
  have hb' : b • q.pullbackSectionsLE L Vf Ub inf_le_left e =
      ψi.hom.app Ub (a.pullbackSectionsLE L Vf Ub inf_le_right e) := hb
  have hidx : i = j := (congrArg core.indexAt hfix).symm
  exact divisorRestrictionSpecial_section_hypothesis_dual a q
    g.deformationCartier.toInvertibleSheaf ψi ψd dualAt hdual (fun b => rfl) y z Vf e he_locus
    hyVf Ub rfl b hb' hzUb hevalb hyq hya frames i j hidx rfl U source target hz rfl rfl rfl

end HodgeAtoms
