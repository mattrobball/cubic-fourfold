module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.ProjF1DegreeOneChart.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For a degree-one generated graded ring `𝒜`, if a morphism `sU : Z ⟶ Proj 𝒜` admits a
trivialization `γ : sU^* 𝒪(1) ≅ 𝒪_Z` sending the pulled-back section `b₀ / 1` (`b₀ ∈ 𝒜 1`) to
`1 ∈ Γ(Z, ⊤)`, then `sU` lands inside the standard affine chart `D₊(b₀)` and its chart ring
homomorphism sends every ratio `z / b₀` (`z ∈ 𝒜 1`) to `γ(sU^*(z / 1))`. -/
@[blueprint "HodgeAtoms.Stack.proj_basicOpen_and_chartHomEquiv_of_twistIso"]
theorem proj_basicOpen_and_chartHomEquiv_of_twistIso
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤)
    {b₀ : A} (hb₀ : b₀ ∈ 𝒜 1)
    {Z : Scheme.{u}} (sU : Z ⟶ Proj 𝒜)
    (γ : (Scheme.Modules.pullback sU).obj (Proj.twistingSheaf 𝒜 1) ≅ 𝟙_ Z.Modules)
    (hγ_one : Scheme.Modules.Hom.app γ.hom ⊤
        (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
          (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩)) =
        (1 : Γ(Z, ⊤))) :
    ∃ hsU_open : sU ⁻¹ᵁ Proj.basicOpen 𝒜 b₀ = ⊤,
      ∀ (z : A) (hz : z ∈ 𝒜 1),
        (Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 hb₀ Nat.one_pos
            Z ⟨sU, hsU_open⟩)
          (HomogeneousLocalization.Away.mk 𝒜 hb₀ 1 z (by simpa using hz)) =
        (show Γ(Z, ⊤) from
          Scheme.Modules.Hom.app γ.hom ⊤
            (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
              (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨z, hz⟩))) := by
  have hsU_open : sU ⁻¹ᵁ Proj.basicOpen 𝒜 b₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hcov : ⨆ g : 𝒜 1, Proj.basicOpen 𝒜 (g : A) = ⊤ :=
      Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top 𝒜 hgen
    have hx_cov : sU.base x ∈ ⨆ g : 𝒜 1, Proj.basicOpen 𝒜 (g : A) := by
      rw [hcov]; trivial
    obtain ⟨g, hgx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_cov
    let V : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (g : A)
    let W : Z.Opens := sU ⁻¹ᵁ V
    have hxW : x ∈ W := hgx
    let frac : HomogeneousLocalization.Away 𝒜 (g : A) :=
      HomogeneousLocalization.Away.mk 𝒜 g.property 1 b₀ (by simpa using hb₀)
    have hrel : (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
          (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩) =
        Proj.awayToSection 𝒜 (g : A) frac •
          Proj.twistingSheaf.chartGenerator 1 (g : A) g.property V le_rfl := by
      rw [Proj.res_toTwistingSheaf]
      exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 ⟨b₀, hb₀⟩ g.property
    have hpull_rel : Scheme.Modules.Hom.app γ.hom W
          (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) V
            ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
              (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩))) =
        (1 : Γ(Z, W)) := by
      rw [← Scheme.Hom.pullbackSections_restrict]
      have hnat := Scheme.Modules.Hom.naturality_apply γ.hom (homOfLE (le_top : W ≤ ⊤))
        (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
          (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩))
      have h1 : Scheme.Modules.Hom.app γ.hom W
            (((Scheme.Modules.pullback sU).obj (Proj.twistingSheaf 𝒜 1)).presheaf.map
              ((TopologicalSpace.Opens.map sU.base).map (homOfLE (le_top : V ≤ ⊤))).op
              (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
                (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩))) =
          (𝟙_ Z.Modules).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
            (Scheme.Modules.Hom.app γ.hom ⊤
              (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
                (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩))) := hnat
      rw [h1, hγ_one]
      exact map_one (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
    have hsmul_rel : Scheme.Modules.Hom.app γ.hom W
          (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) V
            (Proj.awayToSection 𝒜 (g : A) frac •
              Proj.twistingSheaf.chartGenerator 1 (g : A) g.property V le_rfl)) =
        sU.app V (Proj.awayToSection 𝒜 (g : A) frac) •
          Scheme.Modules.Hom.app γ.hom W (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) V
            (Proj.twistingSheaf.chartGenerator 1 (g : A) g.property V le_rfl)) := by
      rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    rw [hrel, hsmul_rel] at hpull_rel
    let r : Γ(Z, W) := sU.app V (Proj.awayToSection 𝒜 (g : A) frac)
    let c : Γ(Z, W) := Scheme.Modules.Hom.app γ.hom W
      (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) V
        (Proj.twistingSheaf.chartGenerator 1 (g : A) g.property V le_rfl))
    have hrc : r * c = 1 := hpull_rel
    have hr_unit : IsUnit r := ⟨⟨r, c, hrc, (mul_comm c r).trans hrc⟩, rfl⟩
    have hx_basic : x ∈ Z.basicOpen r := by
      rw [Scheme.mem_basicOpen _ _ _ hxW]
      exact hr_unit.map (Z.presheaf.germ W x hxW).hom
    have hpre_basic : Z.basicOpen r =
        sU ⁻¹ᵁ (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 (g : A) frac) :=
      (Scheme.Hom.preimage_basicOpen sU _).symm
    rw [hpre_basic, Proj.basicOpen_awayToSection_mk] at hx_basic
    exact (Proj.basicOpen_mul 𝒜 _ _ ▸ hx_basic).2
  refine ⟨hsU_open, fun z hz => ?_⟩
  have hchart_app (w : HomogeneousLocalization.Away 𝒜 b₀) :
      (Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 hb₀ Nat.one_pos
          Z ⟨sU, hsU_open⟩) w =
        sU.appLE (Proj.basicOpen 𝒜 b₀) ⊤ hsU_open.ge (Proj.awayToSection 𝒜 b₀ w) := by
    let g' : Z ⟶ (Proj.basicOpen 𝒜 b₀).toScheme :=
      Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 b₀)
        ⟨sU, hsU_open⟩
    have hg' : g' ≫ (Proj.basicOpen 𝒜 b₀).ι = sU :=
      IsOpenImmersion.lift_fac _ _ _
    have h1 : Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 hb₀ Nat.one_pos
          Z ⟨sU, hsU_open⟩ =
        (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec 𝒜 b₀).app ⊤ ≫ g'.app ⊤ := by
      change (Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.specHomEquiv _ Z)
          (g' ≫ (Proj.basicOpenIsoSpec 𝒜 b₀ hb₀ Nat.one_pos).hom) = _
      simp only [Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.specHomEquiv,
        opEquiv, Proj.basicOpenIsoSpec_hom]
      rfl
    have happLE_congr : ∀ {f₁ f₂ : Z ⟶ Proj 𝒜} (hf : f₁ = f₂)
        (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ Proj.basicOpen 𝒜 b₀) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ Proj.basicOpen 𝒜 b₀),
        f₁.appLE (Proj.basicOpen 𝒜 b₀) ⊤ h₁ = f₂.appLE (Proj.basicOpen 𝒜 b₀) ⊤ h₂ := by
      rintro f₁ _ rfl h₁ h₂
      rfl
    have hmor : Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 hb₀ Nat.one_pos
          Z ⟨sU, hsU_open⟩ =
        Proj.awayToSection 𝒜 b₀ ≫ sU.appLE (Proj.basicOpen 𝒜 b₀) ⊤ hsU_open.ge := by
      rw [h1, Proj.basicOpenToSpec_app_top]
      have hcancel : (Scheme.ΓSpecIso ↧(HomogeneousLocalization.Away 𝒜 b₀)).inv ≫
            ((Scheme.ΓSpecIso ↧(HomogeneousLocalization.Away 𝒜 b₀)).hom ≫
              Proj.awayToSection 𝒜 b₀ ≫ (Proj.basicOpen 𝒜 b₀).topIso.inv) ≫ g'.app ⊤ =
          Proj.awayToSection 𝒜 b₀ ≫ (Proj.basicOpen 𝒜 b₀).topIso.inv ≫ g'.app ⊤ := by
        erw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
      refine hcancel.trans ?_
      congr 1
      have hcomp : (g' ≫ (Proj.basicOpen 𝒜 b₀).ι).appLE (Proj.basicOpen 𝒜 b₀) ⊤
            (by rw [hg']; exact hsU_open.ge) =
          (Proj.basicOpen 𝒜 b₀).topIso.inv ≫ g'.app ⊤ := by
        rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_app, Scheme.Opens.topIso_inv]
        dsimp only [Scheme.Hom.appLE]
        have hpre : (Proj.basicOpen 𝒜 b₀).ι ⁻¹ᵁ Proj.basicOpen 𝒜 b₀ = ⊤ :=
          (Proj.basicOpen 𝒜 b₀).ι_preimage_self
        have hnat := (g'.naturality (homOfLE (by rw [hpre] : ⊤ ≤
          (Proj.basicOpen 𝒜 b₀).ι ⁻¹ᵁ Proj.basicOpen 𝒜 b₀)).op).symm
        exact (congrArg _ hnat).trans (by
          erw [← Category.assoc])
      exact hcomp.symm.trans (happLE_congr hg' _ hsU_open.ge)
    rw [hmor]
    rfl
  rw [hchart_app]
  let frac_z : HomogeneousLocalization.Away 𝒜 b₀ :=
    HomogeneousLocalization.Away.mk 𝒜 hb₀ 1 z (by simpa using hz)
  have hrel_z : (Proj.twistingSheaf 𝒜 1).presheaf.map
        (homOfLE (le_top : Proj.basicOpen 𝒜 b₀ ≤ ⊤)).op
        (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨z, hz⟩) =
      Proj.awayToSection 𝒜 b₀ frac_z •
        (Proj.twistingSheaf 𝒜 1).presheaf.map
          (homOfLE (le_top : Proj.basicOpen 𝒜 b₀ ≤ ⊤)).op
          (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩) := by
    rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf,
      Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one b₀ hb₀ _ le_rfl]
    exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 ⟨z, hz⟩ hb₀
  have hpull_z := congrArg (fun t => Scheme.Modules.Hom.app γ.hom ⊤
      (sU.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) (Proj.basicOpen 𝒜 b₀) ⊤ hsU_open.ge t))
    hrel_z
  rw [Scheme.Hom.pullbackSectionsLE_map, Scheme.Hom.pullbackSectionsLE_top,
    map_smulₛₗ, Scheme.Hom.pullbackSectionsLE_map, Scheme.Hom.pullbackSectionsLE_top] at hpull_z
  · have hsmul := Scheme.Modules.Hom.app_smul γ.hom
      (sU.appLE (Proj.basicOpen 𝒜 b₀) ⊤ hsU_open.ge (Proj.awayToSection 𝒜 b₀ frac_z))
      (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
        (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨b₀, hb₀⟩))
    rw [hγ_one] at hsmul
    exact (mul_one _).symm.trans (hpull_z.trans hsmul).symm
  · exact le_top
  · exact le_top

end HodgeAtoms.Stack
