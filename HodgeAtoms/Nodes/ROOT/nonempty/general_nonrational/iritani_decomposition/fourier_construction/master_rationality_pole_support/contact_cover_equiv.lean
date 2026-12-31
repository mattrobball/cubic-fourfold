module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_restricted_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_word_of_mixed_chern.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_gysin_chern

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_euler_transport

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ContactCoverLine
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».analytic_line_linearization.pullback_generator_multiple
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open Bundle
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory Topology

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- An isomorphism between pullbacks of two locally free rank-one sheaves relates the pulled-back
frame generators on the overlap of preimages by a unit scalar. -/
theorem contact_cover_unit_exists {UX X0 W0 : Scheme.{0}}
    (q0 : UX ⟶ X0) (c0 : UX ⟶ W0) (L0 : X0.Modules) (M0 : W0.Modules)
    (α0 : (Scheme.Modules.pullback c0).obj M0 ≅ (Scheme.Modules.pullback q0).obj L0)
    {Ui : X0.Opens} {Uk : W0.Opens}
    (tL : SheafOfModules.free (R := X0.ringCatSheaf.over Ui) PUnit ≅ L0.over Ui)
    (tM : SheafOfModules.free (R := W0.ringCatSheaf.over Uk) PUnit ≅ M0.over Uk) :
    let Ω : UX.Opens := q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk
    ∃ u : Γ(UX, Ω)ˣ,
      α0.inv.app Ω
          (q0.pullbackSectionsLE L0 Ui Ω inf_le_left
            (Scheme.Modules.trivializationGenerator L0 tL)) =
        (u : Γ(UX, Ω)) •
          c0.pullbackSectionsLE M0 Uk Ω inf_le_right
            (Scheme.Modules.trivializationGenerator M0 tM) ∧
      α0.hom.app Ω
          (c0.pullbackSectionsLE M0 Uk Ω inf_le_right
            (Scheme.Modules.trivializationGenerator M0 tM)) =
        ((u⁻¹ : Γ(UX, Ω)ˣ) : Γ(UX, Ω)) •
          q0.pullbackSectionsLE L0 Ui Ω inf_le_left
            (Scheme.Modules.trivializationGenerator L0 tL) := by
  intro Ω
  let sL := q0.pullbackSectionsLE L0 Ui Ω inf_le_left
    (Scheme.Modules.trivializationGenerator L0 tL)
  let sM := c0.pullbackSectionsLE M0 Uk Ω inf_le_right
    (Scheme.Modules.trivializationGenerator M0 tM)
  obtain ⟨d, hd⟩ := (existsUnique_smul_pullbackSectionsLE_trivializationGenerator
    c0 M0 tM (W := Ω) inf_le_right (α0.inv.app Ω sL)).exists
  obtain ⟨d', hd'⟩ := (existsUnique_smul_pullbackSectionsLE_trivializationGenerator
    q0 L0 tL (W := Ω) inf_le_left (α0.hom.app Ω sM)).exists
  have hdd' : d * d' = 1 := by
    have hcomp : α0.hom.app Ω (α0.inv.app Ω sL) = sL := by
      have h := congrArg (fun φ => φ.app Ω sL) α0.inv_hom_id
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using h
    have h1 : sL = (d * d') • sL := by
      calc sL = α0.hom.app Ω (α0.inv.app Ω sL) := hcomp.symm
        _ = α0.hom.app Ω (d • sM) := by rw [hd]
        _ = d • α0.hom.app Ω sM := Scheme.Modules.Hom.app_smul _ _ _
        _ = d • (d' • sL) := by rw [hd']
        _ = (d * d') • sL := by rw [smul_smul]
    have h2 : sL = (1 : Γ(UX, Ω)) • sL := (one_smul _ _).symm
    exact (existsUnique_smul_pullbackSectionsLE_trivializationGenerator
      q0 L0 tL (W := Ω) inf_le_left sL).unique h1 h2
  exact ⟨⟨d, d', hdd', (mul_comm d' d).trans hdd'⟩, hd, hd'⟩

/-- Frame-change compatibility for the scalar matrix coefficient of a morphism between pullbacks
of two locally free rank-one sheaves. -/
theorem contact_cover_frame_change {UX X0 W0 : Scheme.{0}}
    (q0 : UX ⟶ X0) (c0 : UX ⟶ W0) (L0 : X0.Modules) (M0 : W0.Modules)
    (φ : (Scheme.Modules.pullback q0).obj L0 ⟶ (Scheme.Modules.pullback c0).obj M0)
    {Ui Ui' : X0.Opens} {Uk Uk' : W0.Opens}
    (tL : SheafOfModules.free (R := X0.ringCatSheaf.over Ui) PUnit ≅ L0.over Ui)
    (tL' : SheafOfModules.free (R := X0.ringCatSheaf.over Ui') PUnit ≅ L0.over Ui')
    (tM : SheafOfModules.free (R := W0.ringCatSheaf.over Uk) PUnit ≅ M0.over Uk)
    (tM' : SheafOfModules.free (R := W0.ringCatSheaf.over Uk') PUnit ≅ M0.over Uk')
    (gL : Γ(X0, Ui ⊓ Ui')) (gM : Γ(W0, Uk ⊓ Uk'))
    (hgL : L0.presheaf.map (TopologicalSpace.Opens.infLELeft Ui Ui').op
        (Scheme.Modules.trivializationGenerator L0 tL) =
      gL • L0.presheaf.map (TopologicalSpace.Opens.infLERight Ui Ui').op
        (Scheme.Modules.trivializationGenerator L0 tL'))
    (hgM : M0.presheaf.map (TopologicalSpace.Opens.infLELeft Uk Uk').op
        (Scheme.Modules.trivializationGenerator M0 tM) =
      gM • M0.presheaf.map (TopologicalSpace.Opens.infLERight Uk Uk').op
        (Scheme.Modules.trivializationGenerator M0 tM'))
    (uIK : Γ(UX, q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (uI'K' : Γ(UX, q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk'))
    (hu1 : φ.app (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
        (q0.pullbackSectionsLE L0 Ui (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_left
          (Scheme.Modules.trivializationGenerator L0 tL)) =
      uIK • c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_right
        (Scheme.Modules.trivializationGenerator M0 tM))
    (hu2 : φ.app (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')
        (q0.pullbackSectionsLE L0 Ui' (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk') inf_le_left
          (Scheme.Modules.trivializationGenerator L0 tL')) =
      uI'K' • c0.pullbackSectionsLE M0 Uk' (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk') inf_le_right
        (Scheme.Modules.trivializationGenerator M0 tM'))
    (hW0q : (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊓ (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk') ≤ q0 ⁻¹ᵁ (Ui ⊓ Ui'))
    (hW0c : (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊓ (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk') ≤ c0 ⁻¹ᵁ (Uk ⊓ Uk')) :
    let W0' : UX.Opens := (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊓ (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')
    UX.presheaf.map (homOfLE (inf_le_left : W0' ≤ q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)).op uIK *
        c0.appLE (Uk ⊓ Uk') W0' hW0c gM =
      q0.appLE (Ui ⊓ Ui') W0' hW0q gL *
        UX.presheaf.map (homOfLE (inf_le_right : W0' ≤ q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')).op uI'K' := by
  intro W0'
  have hi : W0' ≤ q0 ⁻¹ᵁ Ui := inf_le_left.trans inf_le_left
  have hi' : W0' ≤ q0 ⁻¹ᵁ Ui' := inf_le_right.trans inf_le_left
  have hk : W0' ≤ c0 ⁻¹ᵁ Uk := inf_le_left.trans inf_le_right
  have hk' : W0' ≤ c0 ⁻¹ᵁ Uk' := inf_le_right.trans inf_le_right
  have hway1 : φ.app W0' (q0.pullbackSectionsLE L0 Ui W0' hi
        (Scheme.Modules.trivializationGenerator L0 tL)) =
      (UX.presheaf.map (homOfLE (inf_le_left : W0' ≤ q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)).op uIK *
        c0.appLE (Uk ⊓ Uk') W0' hW0c gM) •
        c0.pullbackSectionsLE M0 Uk' W0' hk'
          (Scheme.Modules.trivializationGenerator M0 tM') := by
    rw [← Scheme.Hom.presheaf_map_pullbackSectionsLE q0 L0 Ui (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
        inf_le_left (homOfLE (inf_le_left : W0' ≤ q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)) _,
      Scheme.Modules.Hom.naturality_apply, hu1, Scheme.Modules.map_smul,
      Scheme.Hom.presheaf_map_pullbackSectionsLE,
      ← Scheme.Hom.pullbackSectionsLE_map c0 M0 Uk W0' hk
        (TopologicalSpace.Opens.infLELeft Uk Uk') hW0c _,
      hgM, map_smulₛₗ,
      Scheme.Hom.pullbackSectionsLE_map c0 M0 Uk' W0' hk'
        (TopologicalSpace.Opens.infLERight Uk Uk') hW0c _,
      smul_smul]
  have hway2 : φ.app W0' (q0.pullbackSectionsLE L0 Ui W0' hi
        (Scheme.Modules.trivializationGenerator L0 tL)) =
      (q0.appLE (Ui ⊓ Ui') W0' hW0q gL *
        UX.presheaf.map (homOfLE (inf_le_right : W0' ≤ q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')).op uI'K') •
        c0.pullbackSectionsLE M0 Uk' W0' hk'
          (Scheme.Modules.trivializationGenerator M0 tM') := by
    rw [← Scheme.Hom.pullbackSectionsLE_map q0 L0 Ui W0' hi
        (TopologicalSpace.Opens.infLELeft Ui Ui') hW0q _,
      hgL, map_smulₛₗ,
      Scheme.Hom.pullbackSectionsLE_map q0 L0 Ui' W0' hi'
        (TopologicalSpace.Opens.infLERight Ui Ui') hW0q _,
      Scheme.Modules.Hom.app_smul,
      ← Scheme.Hom.presheaf_map_pullbackSectionsLE q0 L0 Ui' (q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')
        inf_le_left (homOfLE (inf_le_right : W0' ≤ q0 ⁻¹ᵁ Ui' ⊓ c0 ⁻¹ᵁ Uk')) _,
      Scheme.Modules.Hom.naturality_apply, hu2, Scheme.Modules.map_smul,
      Scheme.Hom.presheaf_map_pullbackSectionsLE, smul_smul]
  exact (existsUnique_smul_pullbackSectionsLE_trivializationGenerator
    c0 M0 tM' (W := W0') hk'
    (φ.app W0' (q0.pullbackSectionsLE L0 Ui W0' hi
      (Scheme.Modules.trivializationGenerator L0 tL)))).unique hway1 hway2

/-- Chasing a pulled-back frame generator along the left-hand side of the orbit-cover comparison
diagram evaluates to the pulled-back cover coefficient times the pulled-back base generator. -/
theorem contact_cover_orbit_lhs {S0 UX TX X0 W0 : Scheme.{0}}
    (r0 r0' : S0 ⟶ UX) (z0 : S0 ⟶ TX) (q0 : UX ⟶ X0) (c0 : UX ⟶ W0) (a0 pT0 : TX ⟶ X0)
    (ha0 : r0' ≫ q0 = z0 ≫ a0) (hp0 : z0 ≫ pT0 = r0 ≫ q0)
    (L0 : X0.Modules) (M0 : W0.Modules)
    (α0 : (Scheme.Modules.pullback c0).obj M0 ⟶ (Scheme.Modules.pullback q0).obj L0)
    (β0 : (Scheme.Modules.pullback a0).obj L0 ⟶ (Scheme.Modules.pullback pT0).obj L0)
    {Ui Uj : X0.Opens} {Uk : W0.Opens}
    (sLi : Γ(L0, Ui)) (sLj : Γ(L0, Uj)) (sMk : Γ(M0, Uk))
    (uJK : Γ(UX, q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk))
    (hαJK : α0.app (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk)
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk) =
      uJK • q0.pullbackSectionsLE L0 Uj (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_left sLj)
    (hr0 : (⊤ : S0.Opens) ≤ r0 ⁻¹ᵁ (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (hr0' : (⊤ : S0.Opens) ≤ r0' ⁻¹ᵁ (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk))
    (hz0 : (⊤ : S0.Opens) ≤ z0 ⁻¹ᵁ (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj))
    (lam0 : Γ(S0, ⊤))
    (hlift0 : lam0 • z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
        (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
        (β0.app (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj)
          (a0.pullbackSectionsLE L0 Uj (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_right sLj)) =
      z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
        (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
        (pT0.pullbackSectionsLE L0 Ui (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_left sLi)) :
    let σ0 : Γ(((Scheme.Modules.pullback r0').obj ((Scheme.Modules.pullback c0).obj M0)), ⊤) :=
      r0'.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
    lam0 • ((Scheme.Modules.pullbackCongr hp0).hom.app L0).app ⊤
      (((Scheme.Modules.pullbackComp z0 pT0).hom.app L0).app ⊤
        (((Scheme.Modules.pullback z0).map β0).app ⊤
          (((Scheme.Modules.pullbackComp z0 a0).inv.app L0).app ⊤
            (((Scheme.Modules.pullbackCongr ha0).hom.app L0).app ⊤
              (((Scheme.Modules.pullbackComp r0' q0).hom.app L0).app ⊤
                (((Scheme.Modules.pullback r0').map α0).app ⊤ σ0)))))) =
    r0'.appLE (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0' uJK •
      (r0 ≫ q0).pullbackSectionsLE L0 Ui ⊤ (hr0.trans (fun _ hy => hy.1)) sLi := by
  dsimp only
  let σ0 : Γ(((Scheme.Modules.pullback r0').obj ((Scheme.Modules.pullback c0).obj M0)), ⊤) :=
    r0'.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
      (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
  have hL1 := Scheme.Hom.pullbackSectionsLE_naturality r0'
    ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0' α0
    (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
  have hL2 := Scheme.Hom.pullbackSectionsLE_comp_hom q0 L0 Uj r0' (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk)
    inf_le_left hr0' sLj
  have hL3 := Scheme.Hom.pullbackSectionsLE_congr (r0' ≫ q0) L0 Uj ⊤
    (hr0'.trans (fun _ hy => hy.1)) ha0 sLj
  have hL4 := Scheme.Hom.pullbackSectionsLE_comp a0 L0 Uj z0 (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj)
    inf_le_right hz0 sLj
  have hL5 := Scheme.Hom.pullbackSectionsLE_naturality z0
    ((Scheme.Modules.pullback a0).obj L0) (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0 β0
    (a0.pullbackSectionsLE L0 Uj (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_right sLj)
  have hL6 := Scheme.Hom.pullbackSectionsLE_comp_hom pT0 L0 Ui z0 (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj)
    inf_le_left hz0 sLi
  have hL7 := Scheme.Hom.pullbackSectionsLE_congr (z0 ≫ pT0) L0 Ui ⊤
    (hz0.trans (fun _ hy => hy.1)) hp0 sLi
  let cJK : Γ(S0, ⊤) := r0'.appLE (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0' uJK
  let y1 := ((Scheme.Modules.pullback r0').map α0).app ⊤ σ0
  let y2 := ((Scheme.Modules.pullbackComp r0' q0).hom.app L0).app ⊤ y1
  let y3 := ((Scheme.Modules.pullbackCongr ha0).hom.app L0).app ⊤ y2
  let y4 := ((Scheme.Modules.pullbackComp z0 a0).inv.app L0).app ⊤ y3
  let y5 := ((Scheme.Modules.pullback z0).map β0).app ⊤ y4
  have s1 : y1 = cJK • r0'.pullbackSectionsLE ((Scheme.Modules.pullback q0).obj L0)
      (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
      (q0.pullbackSectionsLE L0 Uj (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_left sLj) :=
    hL1.trans ((congrArg (r0'.pullbackSectionsLE ((Scheme.Modules.pullback q0).obj L0)
      (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0') hαJK).trans (LinearMap.map_smulₛₗ _ _ _))
  have s2 : y2 = cJK • (r0' ≫ q0).pullbackSectionsLE L0 Uj ⊤
      (hr0'.trans (fun _ hy => hy.1)) sLj :=
    (congrArg (((Scheme.Modules.pullbackComp r0' q0).hom.app L0).app ⊤) s1).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun y => cJK • y) hL2))
  have s3 : y3 = cJK • (z0 ≫ a0).pullbackSectionsLE L0 Uj ⊤
      (hz0.trans (fun _ hy => hy.2)) sLj :=
    (congrArg (((Scheme.Modules.pullbackCongr ha0).hom.app L0).app ⊤) s2).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun y => cJK • y) hL3))
  have s4 : y4 = cJK • z0.pullbackSectionsLE ((Scheme.Modules.pullback a0).obj L0)
      (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
      (a0.pullbackSectionsLE L0 Uj (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_right sLj) :=
    (congrArg (((Scheme.Modules.pullbackComp z0 a0).inv.app L0).app ⊤) s3).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun y => cJK • y) hL4))
  have s5 : y5 = cJK • z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
      (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
      (β0.app (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj)
        (a0.pullbackSectionsLE L0 Uj (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_right sLj)) :=
    (congrArg (((Scheme.Modules.pullback z0).map β0).app ⊤) s4).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun y => cJK • y) hL5))
  have s6 : lam0 • y5 = cJK • z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
      (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
      (pT0.pullbackSectionsLE L0 Ui (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_left sLi) := by
    refine (congrArg (fun y => lam0 • y) s5).trans ?_
    rw [smul_smul, mul_comm lam0 cJK, ← smul_smul]
    exact congrArg (fun y => cJK • y) hlift0
  have s7 : ((Scheme.Modules.pullbackCongr hp0).hom.app L0).app ⊤
        (((Scheme.Modules.pullbackComp z0 pT0).hom.app L0).app ⊤ (lam0 • y5)) =
      cJK • (r0 ≫ q0).pullbackSectionsLE L0 Ui ⊤ (hr0.trans (fun _ hy => hy.1)) sLi := by
    refine (congrArg (fun y => ((Scheme.Modules.pullbackCongr hp0).hom.app L0).app ⊤
      (((Scheme.Modules.pullbackComp z0 pT0).hom.app L0).app ⊤ y)) s6).trans ?_
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    exact congrArg (fun y => cJK • y)
      ((congrArg (((Scheme.Modules.pullbackCongr hp0).hom.app L0).app ⊤) hL6).trans hL7)
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul] at s7
  exact s7

/-- Chasing a pulled-back frame generator along the right-hand side of the orbit-cover comparison
diagram evaluates to the pulled-back cover coefficient times the pulled-back base generator. -/
theorem contact_cover_orbit_rhs {S0 UX X0 W0 : Scheme.{0}}
    (r0 r0' : S0 ⟶ UX) (q0 : UX ⟶ X0) (c0 : UX ⟶ W0)
    (hw0 : r0' ≫ c0 = r0 ≫ c0)
    (L0 : X0.Modules) (M0 : W0.Modules)
    (α0 : (Scheme.Modules.pullback c0).obj M0 ⟶ (Scheme.Modules.pullback q0).obj L0)
    {Ui Uj : X0.Opens} {Uk : W0.Opens}
    (sLi : Γ(L0, Ui)) (sMk : Γ(M0, Uk))
    (uIK : Γ(UX, q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (hαIK : α0.app (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk) =
      uIK • q0.pullbackSectionsLE L0 Ui (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_left sLi)
    (hr0 : (⊤ : S0.Opens) ≤ r0 ⁻¹ᵁ (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (hr0' : (⊤ : S0.Opens) ≤ r0' ⁻¹ᵁ (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk))
    (lam0 : Γ(S0, ⊤)) :
    let σ0 : Γ(((Scheme.Modules.pullback r0').obj ((Scheme.Modules.pullback c0).obj M0)), ⊤) :=
      r0'.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
    lam0 • ((Scheme.Modules.pullbackComp r0 q0).hom.app L0).app ⊤
      (((Scheme.Modules.pullback r0).map α0).app ⊤
        (((Scheme.Modules.pullbackComp r0 c0).inv.app M0).app ⊤
          (((Scheme.Modules.pullbackCongr hw0).hom.app M0).app ⊤
            (((Scheme.Modules.pullbackComp r0' c0).hom.app M0).app ⊤ σ0)))) =
    (lam0 * r0.appLE (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0 uIK) •
      (r0 ≫ q0).pullbackSectionsLE L0 Ui ⊤ (hr0.trans (fun _ hy => hy.1)) sLi := by
  dsimp only
  let σ0 : Γ(((Scheme.Modules.pullback r0').obj ((Scheme.Modules.pullback c0).obj M0)), ⊤) :=
    r0'.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
      (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
  have hR1 := Scheme.Hom.pullbackSectionsLE_comp_hom c0 M0 Uk r0' (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk)
    inf_le_right hr0' sMk
  have hR2 := Scheme.Hom.pullbackSectionsLE_congr (r0' ≫ c0) M0 Uk ⊤
    (hr0'.trans (fun _ hy => hy.2)) hw0 sMk
  have hR3 := Scheme.Hom.pullbackSectionsLE_comp c0 M0 Uk r0 (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
    inf_le_right hr0 sMk
  have hR4 := Scheme.Hom.pullbackSectionsLE_naturality r0
    ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0 α0
    (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
  have hR5 := Scheme.Hom.pullbackSectionsLE_comp_hom q0 L0 Ui r0 (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
    inf_le_left hr0 sLi
  let cIK : Γ(S0, ⊤) := r0.appLE (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0 uIK
  let z1 := ((Scheme.Modules.pullbackComp r0' c0).hom.app M0).app ⊤ σ0
  let z2 := ((Scheme.Modules.pullbackCongr hw0).hom.app M0).app ⊤ z1
  let z3 := ((Scheme.Modules.pullbackComp r0 c0).inv.app M0).app ⊤ z2
  let z4 := ((Scheme.Modules.pullback r0).map α0).app ⊤ z3
  let z5 := ((Scheme.Modules.pullbackComp r0 q0).hom.app L0).app ⊤ z4
  have t1 : z3 = r0.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0)
      (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0
      (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk) :=
    (congrArg (((Scheme.Modules.pullbackComp r0 c0).inv.app M0).app ⊤)
      ((congrArg (((Scheme.Modules.pullbackCongr hw0).hom.app M0).app ⊤) hR1).trans hR2)).trans hR3
  have t2 : z4 = cIK • r0.pullbackSectionsLE ((Scheme.Modules.pullback q0).obj L0)
      (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0
      (q0.pullbackSectionsLE L0 Ui (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_left sLi) :=
    (congrArg (((Scheme.Modules.pullback r0).map α0).app ⊤) t1).trans
      (hR4.trans ((congrArg (r0.pullbackSectionsLE ((Scheme.Modules.pullback q0).obj L0)
        (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0) hαIK).trans (LinearMap.map_smulₛₗ _ _ _)))
  have t3 : z5 = cIK • (r0 ≫ q0).pullbackSectionsLE L0 Ui ⊤ (hr0.trans (fun _ hy => hy.1)) sLi :=
    (congrArg (((Scheme.Modules.pullbackComp r0 q0).hom.app L0).app ⊤) t2).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg (fun y => cIK • y) hR5))
  exact (congrArg (fun y => lam0 • y) t3).trans (smul_smul lam0 cIK _)

/-- Pairing complex points of two schemes over `Spec ℂ` into their product over `Spec ℂ` is
continuous. -/
theorem contact_cover_lift_continuous (U X : Over S) :
    Continuous (fun z : ComplexPoint U × ComplexPoint X =>
      (CartesianMonoidalCategory.lift z.1 z.2 : ComplexPoint (U ⊗ X))) := by
  have hfun : (fun z : ComplexPoint U × ComplexPoint X =>
        (CartesianMonoidalCategory.lift z.1 z.2 : ComplexPoint (U ⊗ X))) =
      fun z => (analyticProductCompatibility U X).symm z := by
    funext z
    apply (analyticProductCompatibility U X).injective
    have h1 : analyticProductCompatibility U X
        (CartesianMonoidalCategory.lift z.1 z.2 : ComplexPoint (U ⊗ X)) = z := by
      rw [analyticProductCompatibility_apply U X (CartesianMonoidalCategory.lift z.1 z.2)]
      exact Prod.ext (CartesianMonoidalCategory.lift_fst z.1 z.2)
        (CartesianMonoidalCategory.lift_snd z.1 z.2)
    exact h1.trans ((analyticProductCompatibility U X).apply_symm_apply z).symm
  rw [hfun]
  exact (analyticProductCompatibility U X).symm.continuous

/-- A family of fibrewise scalar maps between topological line bundles on complex points,
defined by evaluating frame-compatible sections along a continuous map into a complex scheme,
is continuous on total spaces. -/
theorem contact_cover_continuous
    {V : Type*} [TopologicalSpace V]
    (Y1 Y2 Y3 : Over S) (M1 : Y1.left.Modules) (M2 : Y2.left.Modules)
    (t1 : TauCeti.SheafOfModules.LocalTrivializations M1)
    (t2 : TauCeti.SheafOfModules.LocalTrivializations M2)
    (p : V → ComplexPoint Y1 → ComplexPoint Y2)
    (rPt : V → ComplexPoint Y1 → ComplexPoint Y3)
    (hrPt_cont : Continuous (fun z : V × ComplexPoint Y1 => rPt z.1 z.2))
    (hp_cont : Continuous (fun z : V × ComplexPoint Y1 => p z.1 z.2))
    (Ω : t1.I → t2.I → Y3.left.Opens)
    (cFun : ∀ i k, Γ(Y3.left, Ω i k))
    (hrMem_gen : ∀ v x (i : t1.I) (k : t2.I),
      x ∈ Point.overOpen (t1.X i) → p v x ∈ Point.overOpen (t2.X k) →
      rPt v x ∈ Point.overOpen (Ω i k))
    (e : ∀ v x,
      (topologicalLineBundleOnPoints Y1 M1 t1).Fiber x ≃L[ℂ]
      (topologicalLineBundleOnPoints Y2 M2 t2).Fiber (p v x))
    (he_apply : ∀ v x (w : ℂ),
      e v x w =
        Point.evaluate
          (Ω ((topologicalLineBundleOnPoints Y1 M1 t1).indexAt x)
            ((topologicalLineBundleOnPoints Y2 M2 t2).indexAt (p v x)))
          (cFun ((topologicalLineBundleOnPoints Y1 M1 t1).indexAt x)
            ((topologicalLineBundleOnPoints Y2 M2 t2).indexAt (p v x)))
          (rPt v x) * w)
    (hframe_eval : ∀ (i i' : t1.I) (k k' : t2.I) (v : V) (x : ComplexPoint Y1) (w : ℂ),
      x ∈ Point.overOpen (t1.X i) → x ∈ Point.overOpen (t1.X i') →
      p v x ∈ Point.overOpen (t2.X k) → p v x ∈ Point.overOpen (t2.X k') →
      (topologicalLineBundleOnPoints Y2 M2 t2).coordChange k k' (p v x)
          (Point.evaluate (Ω i k) (cFun i k) (rPt v x) * w) =
        Point.evaluate (Ω i' k') (cFun i' k') (rPt v x) *
          (topologicalLineBundleOnPoints Y1 M1 t1).coordChange i i' x w) :
    Continuous (fun v : V × TotalSpace ℂ (topologicalLineBundleOnPoints Y1 M1 t1).Fiber =>
      (TotalSpace.mk' ℂ (p v.1 v.2.proj) (e v.1 v.2.proj v.2.snd) :
        TotalSpace ℂ (topologicalLineBundleOnPoints Y2 M2 t2).Fiber)) := by
  let coreL := topologicalLineBundleOnPoints Y1 M1 t1
  let coreM := topologicalLineBundleOnPoints Y2 M2 t2
  have hmemL : ∀ x : ComplexPoint Y1, x ∈ Point.overOpen (t1.X (coreL.indexAt x)) := by
    intro x
    rw [← topologicalLineBundleOnPoints_baseSet Y1 M1 t1]
    exact coreL.mem_baseSet_at x
  have hmemM : ∀ y : ComplexPoint Y2, y ∈ Point.overOpen (t2.X (coreM.indexAt y)) := by
    intro y
    rw [← topologicalLineBundleOnPoints_baseSet Y2 M2 t2]
    exact coreM.mem_baseSet_at y
  have hev_on_gen : ∀ (Uo : Y3.left.Opens) (f : Γ(Y3.left, Uo)),
      ContinuousOn (Point.evaluate Uo f) (Point.overOpen Uo) := by
    intro Uo f
    rw [continuousOn_iff']
    intro O hO
    refine ⟨Point.overOpen Uo ∩ Point.evaluate Uo f ⁻¹' O,
      Point.isOpen_overOpen_inter_preimage Uo f O hO, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [continuous_iff_continuousAt]
  intro ⟨v0, ⟨x0, w0⟩⟩
  set i := coreL.indexAt x0 with hidef
  set k := coreM.indexAt (p v0 x0) with hkdef
  have hcont_proj : ContinuousAt
      (fun z : V × TotalSpace ℂ coreL.Fiber => p z.1 z.2.proj) (v0, ⟨x0, w0⟩) :=
    (hp_cont.comp (continuous_fst.prodMk (coreL.continuous_proj.comp continuous_snd))).continuousAt
  apply (coreM.localTriv k).continuousAt_of_comp_left
  · exact hcont_proj
  · show p v0 x0 ∈ (coreM.localTriv k).baseSet
    rw [← VectorBundleCore.baseSet_at]
    exact coreM.mem_baseSet_at _
  · let N : Set (V × TotalSpace ℂ coreL.Fiber) :=
      {z | z.2.proj ∈ Point.overOpen (t1.X i) ∧
        p z.1 z.2.proj ∈ Point.overOpen (t2.X k)}
    have hNopen : IsOpen N := by
      show IsOpen {z : V × TotalSpace ℂ coreL.Fiber |
        z.2.proj ∈ Point.overOpen (t1.X i) ∧
          p z.1 z.2.proj ∈ Point.overOpen (t2.X k)}
      rw [Set.ofPred_and]
      exact ((Point.isOpen_overOpen _).preimage
          (coreL.continuous_proj.comp continuous_snd)).inter
        ((Point.isOpen_overOpen _).preimage
          (hp_cont.comp (continuous_fst.prodMk (coreL.continuous_proj.comp continuous_snd))))
    have hz0N : ((v0, ⟨x0, w0⟩) : V × TotalSpace ℂ coreL.Fiber) ∈ N :=
      ⟨hmemL x0, hmemM (p v0 x0)⟩
    have hev_on : ContinuousOn (Point.evaluate (Ω i k) (cFun i k)) (Point.overOpen (Ω i k)) :=
      hev_on_gen (Ω i k) (cFun i k)
    have hev_at : ContinuousAt
        (fun z : V × TotalSpace ℂ coreL.Fiber => Point.evaluate (Ω i k) (cFun i k) (rPt z.1 z.2.proj))
        (v0, ⟨x0, w0⟩) := by
      have hmap : Continuous (fun z : V × TotalSpace ℂ coreL.Fiber => rPt z.1 z.2.proj) :=
        hrPt_cont.comp (continuous_fst.prodMk (coreL.continuous_proj.comp continuous_snd))
      have hMaps : Set.MapsTo (fun z : V × TotalSpace ℂ coreL.Fiber => rPt z.1 z.2.proj)
          N (Point.overOpen (Ω i k)) :=
        fun z hz => hrMem_gen z.1 z.2.proj i k hz.1 hz.2
      exact (hev_on.comp hmap.continuousOn hMaps).continuousAt (hNopen.mem_nhds hz0N)
    have hw_at : ContinuousAt
        (fun z : V × TotalSpace ℂ coreL.Fiber => ((coreL.localTriv i) z.2).2) (v0, ⟨x0, w0⟩) := by
      apply ContinuousAt.snd
      apply ContinuousAt.comp _ continuousAt_snd
      exact (coreL.localTriv i).continuousOn.continuousAt
        ((coreL.localTriv i).open_source.mem_nhds (by
          rw [VectorBundleCore.mem_localTriv_source, topologicalLineBundleOnPoints_baseSet]
          exact hmemL x0))
    have hchart_loc : ∀ᶠ z in 𝓝 ((v0, ⟨x0, w0⟩) : V × TotalSpace ℂ coreL.Fiber),
        ((coreM.localTriv k)
            (TotalSpace.mk' ℂ (p z.1 z.2.proj) (e z.1 z.2.proj z.2.snd))).2 =
          Point.evaluate (Ω i k) (cFun i k) (rPt z.1 z.2.proj) *
            ((coreL.localTriv i) z.2).2 := by
      refine Filter.eventually_of_mem (hNopen.mem_nhds hz0N) ?_
      rintro ⟨v, ⟨x, w⟩⟩ ⟨hxi, hyk⟩
      set i' := coreL.indexAt x
      set k' := coreM.indexAt (p v x)
      simp only [TotalSpace.mk', VectorBundleCore.localTriv_apply]
      let wC : ℂ := w
      change (topologicalLineBundleOnPoints Y2 M2 t2).coordChange k' k (p v x) (e v x wC) =
        Point.evaluate (Ω i k) (cFun i k) (rPt v x) *
          (topologicalLineBundleOnPoints Y1 M1 t1).coordChange i' i x wC
      rw [he_apply v x wC]
      exact hframe_eval i' i k' k v x wC (hmemL x) hxi (hmemM (p v x)) hyk
    have hcont2 : ContinuousAt
        (fun z : V × TotalSpace ℂ coreL.Fiber =>
          ((coreM.localTriv k)
            (TotalSpace.mk' ℂ (p z.1 z.2.proj) (e z.1 z.2.proj z.2.snd))).2)
        (v0, ⟨x0, w0⟩) :=
      (continuousAt_congr hchart_loc).mpr (hev_at.mul hw_at)
    exact hcont_proj.prodMk hcont2

open Scheme.Modules in
theorem contact_cover_orbit_coeff {S0 UX TX X0 W0 : Scheme.{0}}
    (r0 r0' : S0 ⟶ UX) (z0 : S0 ⟶ TX) (q0 : UX ⟶ X0) (c0 : UX ⟶ W0) (a0 pT0 : TX ⟶ X0)
    (L0 : X0.Modules) (M0 : W0.Modules)
    (α0 : (Scheme.Modules.pullback c0).obj M0 ⟶ (Scheme.Modules.pullback q0).obj L0)
    (β0 : (Scheme.Modules.pullback a0).obj L0 ⟶ (Scheme.Modules.pullback pT0).obj L0)
    {Ui Uj : X0.Opens} {Uk : W0.Opens}
    (tLi : SheafOfModules.free (R := X0.ringCatSheaf.over Ui) PUnit ≅ L0.over Ui) (sLj : Γ(L0, Uj)) (sMk : Γ(M0, Uk))
    (uJK : Γ(UX, q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk))
    (hαJK : α0.app (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk)
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk) =
      uJK • q0.pullbackSectionsLE L0 Uj (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_left sLj)
    (uIK : Γ(UX, q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (hαIK : α0.app (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk)
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk) =
      uIK • q0.pullbackSectionsLE L0 Ui (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) inf_le_left (Scheme.Modules.trivializationGenerator L0 tLi))
    (hr0 : (⊤ : S0.Opens) ≤ r0 ⁻¹ᵁ (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk))
    (hr0' : (⊤ : S0.Opens) ≤ r0' ⁻¹ᵁ (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk))
    (lam0 one0 : Γ(S0, ⊤)) (hone0 : one0 = 1)
    (hl : ∃ hz0 : (⊤ : S0.Opens) ≤ z0 ⁻¹ᵁ (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj),
      lam0 • z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
        (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
        (β0.app (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj)
          (a0.pullbackSectionsLE L0 Uj (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_right sLj)) =
      one0 • z0.pullbackSectionsLE ((Scheme.Modules.pullback pT0).obj L0)
        (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) ⊤ hz0
        (pT0.pullbackSectionsLE L0 Ui (pT0 ⁻¹ᵁ Ui ⊓ a0 ⁻¹ᵁ Uj) inf_le_left (Scheme.Modules.trivializationGenerator L0 tLi)))
    (he : ∃ (hw0 : r0' ≫ c0 = r0 ≫ c0)
        (ha0 : r0' ≫ q0 = z0 ≫ a0) (hp0 : z0 ≫ pT0 = r0 ≫ q0),
          (Scheme.Modules.pullback r0').map α0 ≫
            (Scheme.Modules.pullbackComp r0' q0).hom.app L0 ≫ (Scheme.Modules.pullbackCongr ha0).hom.app L0 ≫
            (Scheme.Modules.pullbackComp z0 a0).inv.app L0 ≫ (Scheme.Modules.pullback z0).map β0 ≫
            (Scheme.Modules.pullbackComp z0 pT0).hom.app L0 ≫ (Scheme.Modules.pullbackCongr hp0).hom.app L0 =
          (Scheme.Modules.pullbackComp r0' c0).hom.app M0 ≫ (Scheme.Modules.pullbackCongr hw0).hom.app M0 ≫
            (Scheme.Modules.pullbackComp r0 c0).inv.app M0 ≫ (Scheme.Modules.pullback r0).map α0 ≫
            (Scheme.Modules.pullbackComp r0 q0).hom.app L0) :
    r0'.appLE (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0' uJK =
      lam0 * r0.appLE (q0 ⁻¹ᵁ Ui ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0 uIK := by
  obtain ⟨hz0, hlift0⟩ := hl
  rw [hone0, one_smul] at hlift0
  obtain ⟨hw0, ha0, hp0, heq⟩ := he
  let σ0 := r0'.pullbackSectionsLE ((Scheme.Modules.pullback c0).obj M0) (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0'
        (c0.pullbackSectionsLE M0 Uk (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) inf_le_right sMk)
  have hσ0 := congrArg (fun F => lam0 • F.app ⊤ σ0) heq
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hσ0
  have hL := contact_cover_orbit_lhs r0 r0' z0 q0 c0 a0 pT0 ha0 hp0 L0 M0 α0 β0
    (Scheme.Modules.trivializationGenerator L0 tLi) sLj sMk uJK hαJK hr0 hr0' hz0 lam0 hlift0
  have hR := contact_cover_orbit_rhs r0 r0' q0 c0 hw0 L0 M0 α0
    (Scheme.Modules.trivializationGenerator L0 tLi) sMk uIK hαIK hr0 hr0' lam0
  exact (existsUnique_smul_pullbackSectionsLE_trivializationGenerator
    (r0 ≫ q0) L0 tLi (W := ⊤) (hr0.trans (fun _ hy => hy.1))
    (r0'.appLE (q0 ⁻¹ᵁ Uj ⊓ c0 ⁻¹ᵁ Uk) ⊤ hr0' uJK •
      (r0 ≫ q0).pullbackSectionsLE L0 Ui ⊤ (hr0.trans (fun _ hy => hy.1))
        (Scheme.Modules.trivializationGenerator L0 tLi))).unique rfl
          (hL.symm.trans (hσ0.trans hR))

/-- Evaluating the orbit-cover pullback comparison diagram on a pulled-back frame generator
relates the cover coefficients in `Γ(Spec ℂ, ⊤)` by the linearization scalar. -/
theorem contact_cover_orbit_section_eq
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act L.obj)
    (A : AnalyticLineLinearization X.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T₀).X (Over.mk X.hom) := act
    ∀ (s : ℕ) (U W : Over S)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X ⟶ W) (M : InvertibleSheaf W.left)
      (hcov : ContactCoverLine X act L lin s U W coordinates cover M)
      (uInv : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
        (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I),
        Γ((U ⊗ X).left, (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i ⊓
          cover.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k)ˣ)
      (_ : ∀ i k,
        let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
        let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
        let Ωik : (U ⊗ X).left.Opens :=
          (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓ cover.left ⁻¹ᵁ framesM.X k
        (Classical.choose hcov).hom.app Ωik
            (cover.left.pullbackSectionsLE M.obj (framesM.X k) Ωik inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k))) =
          (((uInv i k)⁻¹ : Γ((U ⊗ X).left, Ωik)ˣ) : Γ((U ⊗ X).left, Ωik)) •
            (CartesianMonoidalCategory.snd U X).left.pullbackSectionsLE L.obj
              (framesL.X i) Ωik inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i)))
      (t : ℂˣ) (u : ComplexPoint U) (x : ComplexPoint X)
      (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I),
      let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
      let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
      let coreL := topologicalLineBundleOnPoints X L.obj framesL
      let i := coreL.indexAt x
      let j := coreL.indexAt (t • x)
      let Ωik : (U ⊗ X).left.Opens :=
        (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓ cover.left ⁻¹ᵁ framesM.X k
      let Ωjk : (U ⊗ X).left.Opens :=
        (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X j ⊓ cover.left ⁻¹ᵁ framesM.X k
      let r : S ⟶ (U ⊗ X).left := (CartesianMonoidalCategory.lift u x).left
      let r' : S ⟶ (U ⊗ X).left :=
        (CartesianMonoidalCategory.lift (coordinates.symm (t • coordinates u)) (t • x)).left
      ∀ (hr : (⊤ : (S).Opens) ≤ r ⁻¹ᵁ Ωik)
        (hr' : (⊤ : (S).Opens) ≤ r' ⁻¹ᵁ Ωjk),
        r'.appLE Ωjk ⊤ hr'
            (((uInv j k)⁻¹ : Γ((U ⊗ X).left, Ωjk)ˣ) : Γ((U ⊗ X).left, Ωjk)) =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
              (A.lift t x ((1 : ℂ) : coreL.Fiber x) : ℂ) *
            r.appLE Ωik ⊤ hr
              (((uInv i k)⁻¹ : Γ((U ⊗ X).left, Ωik)ˣ) : Γ((U ⊗ X).left, Ωik)) := by
  let := act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ModObj (T₀).X (Over.mk X.hom) := act
  refine fun s U W coordinates cover M hcov uInv huHom t u x k hr hr' => ?_
  refine contact_cover_orbit_coeff
    (CartesianMonoidalCategory.lift u x).left
    (CartesianMonoidalCategory.lift (contactTranslatedU coordinates t u)
      (contactTranslatedX X act t x)).left
    (CartesianMonoidalCategory.lift (contactTranslatedT t) x).left
    (CartesianMonoidalCategory.snd U X).left cover.left
    (ModObj.smul (M := (T₀).X) (X := X)).left
    (CartesianMonoidalCategory.snd (T₀).X X).left L.obj M.obj
    (Classical.choose hcov).hom (contactLineIso X act L lin).hom
    ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).iso
      ((topologicalLineBundleOnPoints X L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).indexAt x))
    _ _ _ (huHom ((topologicalLineBundleOnPoints X L.obj
       (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).indexAt (t • x)) k)
    _ (huHom ((topologicalLineBundleOnPoints X L.obj
       (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).indexAt x) k)
    hr hr' _ _ (map_one (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) ?_ ?_
  · exact A.lift_eq t x (1 : ℂ)
  · as_aux_lemma => exact Classical.choose_spec hcov t u x _ _ _ rfl rfl rfl

/-- The fibrewise scalar identifications induced by the inverse of a `ContactCoverLine`
isomorphism are invariant under the lifted torus action. -/
theorem contact_cover_equivariant
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act L.obj)
    (A : AnalyticLineLinearization X.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T₀).X (Over.mk X.hom) := act
    ∀ (s : ℕ) (U W : Over S)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X ⟶ W) (M : InvertibleSheaf W.left)
      (p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → ComplexPoint X → ComplexPoint W)
      (rPt : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → ComplexPoint X → ComplexPoint (U ⊗ X))
      (_ : ∀ v x, rPt v x = CartesianMonoidalCategory.lift (coordinates.symm v) x)
      (_ : ∀ v x, p v x = Point.map cover (rPt v x))
      (hcov : ContactCoverLine X act L lin s U W coordinates cover M)
      (uInv : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
        (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I),
        Γ((U ⊗ X).left, (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i ⊓
          cover.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k)ˣ)
      (_ : ∀ i k,
        let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
        let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
        let Ωik : (U ⊗ X).left.Opens :=
          (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓ cover.left ⁻¹ᵁ framesM.X k
        (Classical.choose hcov).hom.app Ωik
            (cover.left.pullbackSectionsLE M.obj (framesM.X k) Ωik inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k))) =
          (((uInv i k)⁻¹ : Γ((U ⊗ X).left, Ωik)ˣ) : Γ((U ⊗ X).left, Ωik)) •
            (CartesianMonoidalCategory.snd U X).left.pullbackSectionsLE L.obj
              (framesL.X i) Ωik inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i)))
      (_ : ∀ v x i k,
        x ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i) →
        p v x ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k) →
        rPt v x ∈ Point.overOpen ((CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i ⊓
          cover.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k))
      (e : ∀ v x,
        (topologicalLineBundleOnPoints X L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber x ≃L[ℂ]
        (topologicalLineBundleOnPoints W M.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj)).Fiber (p v x))
      (_ : ∀ v x (w : ℂ),
        let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
        let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
        let i := (topologicalLineBundleOnPoints X L.obj framesL).indexAt x
        let k := (topologicalLineBundleOnPoints W M.obj framesM).indexAt (p v x)
        let Ωik : (U ⊗ X).left.Opens :=
          (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓ cover.left ⁻¹ᵁ framesM.X k
        e v x w = Point.evaluate Ωik (↑(uInv i k) : Γ((U ⊗ X).left, Ωik)) (rPt v x) * w),
      ∀ (t : ℂˣ) v x (w : (topologicalLineBundleOnPoints X L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber x),
        (TotalSpace.mk' ℂ (p (t • v) (t • x)) (e (t • v) (t • x) (A.lift t x w)) :
          TotalSpace ℂ (topologicalLineBundleOnPoints W M.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj)).Fiber) =
          TotalSpace.mk' ℂ (p v x) (e v x w) := by
  let _ := act
  let _ : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ModObj (T₀).X (Over.mk X.hom) := act
  intro s U W coordinates cover M p rPt hrPt_def hp_eq_cover hcov uInv huHom
    hrMem_gen e he_apply t v x w
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let coreL := topologicalLineBundleOnPoints X L.obj framesL
  let coreM := topologicalLineBundleOnPoints W M.obj framesM
  let q := (CartesianMonoidalCategory.snd U X).left
  let c := cover.left
  let Ω : framesL.I → framesM.I → (U ⊗ X).left.Opens :=
    fun i k => q ⁻¹ᵁ framesL.X i ⊓ c ⁻¹ᵁ framesM.X k
  have hmemL : ∀ x0 : ComplexPoint X, x0 ∈ Point.overOpen (framesL.X (coreL.indexAt x0)) := by
    intro x0
    rw [← topologicalLineBundleOnPoints_baseSet X L.obj framesL]
    exact coreL.mem_baseSet_at x0
  have hmemM : ∀ y0 : ComplexPoint W, y0 ∈ Point.overOpen (framesM.X (coreM.indexAt y0)) := by
    intro y0
    rw [← topologicalLineBundleOnPoints_baseSet W M.obj framesM]
    exact coreM.mem_baseSet_at y0
  have heval_one : ∀ (Y : Over S) (Uo : Y.left.Opens)
      (z : ComplexPoint Y), z ∈ Point.overOpen Uo →
      Point.evaluate Uo (1 : Γ(Y.left, Uo)) z = 1 := by
    intro Y Uo z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, dite_eq_left hz']
    have hg : (Y.left.presheaf.germ Uo z.underlying hz') 1 = 1 := map_one _
    rw [hg]
    exact map_one _
  have heval_mul : ∀ (Y : Over S) (Uo : Y.left.Opens) (f1 f2 : Γ(Y.left, Uo))
      (z : ComplexPoint Y), z ∈ Point.overOpen Uo →
      Point.evaluate Uo (f1 * f2) z = Point.evaluate Uo f1 z * Point.evaluate Uo f2 z := by
    intro Y Uo f1 f2 z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, Point.evaluate, Point.evaluate, dite_eq_left hz',
      dite_eq_left hz', dite_eq_left hz']
    have hg : (Y.left.presheaf.germ Uo z.underlying hz') (f1 * f2) =
        (Y.left.presheaf.germ Uo z.underlying hz') f1 *
          (Y.left.presheaf.germ Uo z.underlying hz') f2 := map_mul _ _ _
    rw [hg, map_mul]
  have heval_appLE : ∀ (Y : Over S) (Uo : Y.left.Opens) (f : Γ(Y.left, Uo))
      (z : ComplexPoint Y) (hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Uo),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE Uo ⊤ hz f) =
        Point.evaluate Uo f z := by
    intro Y Uo f z hz
    have hz' : z.underlying ∈ Uo := hz trivial
    rw [Point.evaluate, dite_eq_left hz']
    have h := Scheme.germ_stalkClosedPointTo (f := z.left) Uo
      (show z.left (IsLocalRing.closedPoint ℂ) ∈ Uo from hz')
    have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) f
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply] at h2 ⊢
    exact h2.symm
  let u : ComplexPoint U := coordinates.symm v
  let rPt0 : ComplexPoint (U ⊗ X) := CartesianMonoidalCategory.lift u x
  let rPt1 : ComplexPoint (U ⊗ X) :=
    CartesianMonoidalCategory.lift (coordinates.symm (t • coordinates u)) (t • x)
  have hr0_pt : rPt v x = rPt0 := hrPt_def v x
  have hr1_pt : rPt (t • v) (t • x) = rPt1 := by
    change rPt (t • v) (t • x) =
      CartesianMonoidalCategory.lift (coordinates.symm (t • coordinates (coordinates.symm v))) (t • x)
    rw [coordinates.apply_symm_apply v]
    exact hrPt_def (t • v) (t • x)
  have hw0 : rPt1.left ≫ c = rPt0.left ≫ c :=
    (Classical.choose_spec hcov t u x _ _ _ rfl rfl rfl).1
  let r : S ⟶ (U ⊗ X).left := rPt0.left
  let r' : S ⟶ (U ⊗ X).left := rPt1.left
  have hp_inv : p (t • v) (t • x) = p v x := by
    rw [hp_eq_cover (t • v) (t • x), hp_eq_cover v x, hr1_pt, hr0_pt]
    exact Over.OverMorphism.ext hw0
  set i := coreL.indexAt x with hidef
  set j := coreL.indexAt (t • x) with hjdef
  set k := coreM.indexAt (p v x) with hkdef
  have hk' : coreM.indexAt (p (t • v) (t • x)) = k := congrArg coreM.indexAt hp_inv
  have htop_le : ∀ (Y : Over S) (pt : ComplexPoint Y) (Uo : Y.left.Opens),
      pt ∈ Point.overOpen Uo → (⊤ : (S).Opens) ≤ pt.left ⁻¹ᵁ Uo := by
    intro Y pt Uo hpt y _
    have hy : y = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hy
    exact hpt
  have hmem0 : rPt v x ∈ Point.overOpen (Ω i k) := hrMem_gen v x i k (hmemL x) (hmemM (p v x))
  have hmem' : rPt (t • v) (t • x) ∈ Point.overOpen (Ω j k) :=
    hrMem_gen (t • v) (t • x) j k (hmemL (t • x)) (by rw [hp_inv]; exact hmemM (p v x))
  have hmem0_raw : rPt0 ∈ Point.overOpen (Ω i k) := hr0_pt ▸ hmem0
  have hmem'_raw : rPt1 ∈ Point.overOpen (Ω j k) := hr1_pt ▸ hmem'
  have hr : (⊤ : (S).Opens) ≤ r ⁻¹ᵁ Ω i k := htop_le (U ⊗ X) rPt0 (Ω i k) hmem0_raw
  have hr' : (⊤ : (S).Opens) ≤ r' ⁻¹ᵁ Ω j k := htop_le (U ⊗ X) rPt1 (Ω j k) hmem'_raw
  let oneF : coreL.Fiber x := (1 : ℂ)
  let lam : ℂ := A.lift t x oneF
  let uHomJK : Γ((U ⊗ X).left, Ω j k) := ((uInv j k)⁻¹ : Γ((U ⊗ X).left, Ω j k)ˣ)
  let uHomIK : Γ((U ⊗ X).left, Ω i k) := ((uInv i k)⁻¹ : Γ((U ⊗ X).left, Ω i k)ˣ)
  have hscalar_ring :
      r'.appLE (Ω j k) ⊤ hr' uHomJK =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom lam *
          r.appLE (Ω i k) ⊤ hr uHomIK :=
    contact_cover_orbit_section_eq X act L lin A s U W coordinates cover M
      hcov uInv huHom t u x k hr hr'
  have hΓinv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom lam) = lam := by
    have h := congrArg (fun φ => φ.hom lam) (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
      RingHom.id_apply] using h
  have h1C : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (r'.appLE (Ω j k) ⊤ hr' uHomJK) =
      Point.evaluate (Ω j k) uHomJK (rPt (t • v) (t • x)) := by
    rw [hr1_pt]
    exact heval_appLE (U ⊗ X) (Ω j k) uHomJK rPt1 hr'
  have h2C : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (r.appLE (Ω i k) ⊤ hr uHomIK) =
      Point.evaluate (Ω i k) uHomIK (rPt v x) := by
    rw [hr0_pt]
    exact heval_appLE (U ⊗ X) (Ω i k) uHomIK rPt0 hr
  have hscalar_C :
      Point.evaluate (Ω j k) uHomJK (rPt (t • v) (t • x)) =
        lam * Point.evaluate (Ω i k) uHomIK (rPt v x) := by
    have h0 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hscalar_ring
    rw [map_mul] at h0
    exact h1C.symm.trans (h0.trans (congrArg₂ (· * ·) hΓinv h2C))
  let E1 : ℂ := Point.evaluate (Ω j k) (uInv j k : Γ((U ⊗ X).left, Ω j k)) (rPt (t • v) (t • x))
  let E0 : ℂ := Point.evaluate (Ω i k) (uInv i k : Γ((U ⊗ X).left, Ω i k)) (rPt v x)
  have hE_inv1 : E1 * Point.evaluate (Ω j k) uHomJK (rPt (t • v) (t • x)) = 1 := by
    rw [← heval_mul (U ⊗ X) (Ω j k) _ _ (rPt (t • v) (t • x)) hmem',
      Units.mul_inv, heval_one (U ⊗ X) (Ω j k) (rPt (t • v) (t • x)) hmem']
  have hE_inv2 : E0 * Point.evaluate (Ω i k) uHomIK (rPt v x) = 1 := by
    rw [← heval_mul (U ⊗ X) (Ω i k) _ _ (rPt v x) hmem0,
      Units.mul_inv, heval_one (U ⊗ X) (Ω i k) (rPt v x) hmem0]
  have hE_eq : E1 * lam = E0 := by
    calc E1 * lam
        = (E1 * lam) * (E0 * Point.evaluate (Ω i k) uHomIK (rPt v x)) := by
          rw [hE_inv2, mul_one]
      _ = E0 * (E1 * (lam * Point.evaluate (Ω i k) uHomIK (rPt v x))) := by ring
      _ = E0 * (E1 * Point.evaluate (Ω j k) uHomJK (rPt (t • v) (t • x))) := by
          rw [← hscalar_C]
      _ = E0 := by rw [hE_inv1, mul_one]
  have hE' :
      Point.evaluate (Ω (coreL.indexAt (t • x)) (coreM.indexAt (p (t • v) (t • x))))
        (uInv (coreL.indexAt (t • x)) (coreM.indexAt (p (t • v) (t • x))) :
          Γ((U ⊗ X).left, _)) (rPt (t • v) (t • x)) = E1 := by
    change (fun m => Point.evaluate (Ω j m) (uInv j m : Γ((U ⊗ X).left, Ω j m))
        (rPt (t • v) (t • x))) (coreM.indexAt (p (t • v) (t • x))) = E1
    rw [hk']
  let wC : ℂ := w
  have hlift_smul : (A.lift t x w : ℂ) = lam * wC := by
    have hw1 : w = wC • oneF := by
      change wC = wC * 1
      rw [mul_one]
    conv_lhs => rw [hw1]
    rw [map_smul]
    change wC * lam = lam * wC
    exact mul_comm _ _
  refine Bundle.TotalSpace.ext hp_inv ?_
  refine heq_of_eq ?_
  change (e (t • v) (t • x) (A.lift t x w) : ℂ) = (e v x w : ℂ)
  rw [he_apply (t • v) (t • x) (A.lift t x w), he_apply v x w, hE', hlift_smul, ← mul_assoc, hE_eq]

/-- Evaluating `contact_cover_frame_change` at a complex point of the product scheme yields
frame-change compatibility between the analytic coordinate changes of the two line bundles. -/
theorem contact_cover_frame_coord
    {V : Type*} (U X W : Over S) (L : InvertibleSheaf X.left) (M : InvertibleSheaf W.left)
    (cover : U ⊗ X ⟶ W)
    (αinv : (Scheme.Modules.pullback (CartesianMonoidalCategory.snd U X).left).obj L.obj ⟶
      (Scheme.Modules.pullback cover.left).obj M.obj)
    (p : V → ComplexPoint X → ComplexPoint W)
    (rPt : V → ComplexPoint X → ComplexPoint (U ⊗ X))
    (hp_eq_cover : ∀ v x, p v x = Point.map cover (rPt v x))
    (hrPt_snd : ∀ v x, Point.map (CartesianMonoidalCategory.snd U X) (rPt v x) = x)
    (uInv : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
      (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).I),
      Γ((U ⊗ X).left, (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i ⊓
        cover.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k)ˣ)
    (huInv : ∀ i k,
      let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
      let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
      let Ωik : (U ⊗ X).left.Opens :=
        (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓ cover.left ⁻¹ᵁ framesM.X k
      αinv.app Ωik
          ((CartesianMonoidalCategory.snd U X).left.pullbackSectionsLE L.obj (framesL.X i) Ωik
            inf_le_left (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))) =
        (uInv i k : Γ((U ⊗ X).left, Ωik)) •
          cover.left.pullbackSectionsLE M.obj (framesM.X k) Ωik inf_le_right
            (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k)))
    (hrMem_gen : ∀ v x i k,
      x ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i) →
      p v x ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k) →
      rPt v x ∈ Point.overOpen ((CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i ⊓
        cover.left ⁻¹ᵁ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X k)) :
    let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let Ω : framesL.I → framesM.I → (U ⊗ X).left.Opens :=
      fun i k => (CartesianMonoidalCategory.snd U X).left ⁻¹ᵁ framesL.X i ⊓
        cover.left ⁻¹ᵁ framesM.X k
    ∀ (i i' : framesL.I) (k k' : framesM.I) (v : V) (x : ComplexPoint X) (w : ℂ),
      x ∈ Point.overOpen (framesL.X i) → x ∈ Point.overOpen (framesL.X i') →
      p v x ∈ Point.overOpen (framesM.X k) → p v x ∈ Point.overOpen (framesM.X k') →
      (topologicalLineBundleOnPoints W M.obj framesM).coordChange k k' (p v x)
          (Point.evaluate (Ω i k) (↑(uInv i k) : Γ((U ⊗ X).left, Ω i k)) (rPt v x) * w) =
        Point.evaluate (Ω i' k') (↑(uInv i' k') : Γ((U ⊗ X).left, Ω i' k')) (rPt v x) *
          (topologicalLineBundleOnPoints X L.obj framesL).coordChange i i' x w := by
  dsimp only
  intro i i' k k' v x w hxi hxi' hyk hyk'
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let q := (CartesianMonoidalCategory.snd U X).left
  let c := cover.left
  let Ω : framesL.I → framesM.I → (U ⊗ X).left.Opens :=
    fun i k => q ⁻¹ᵁ framesL.X i ⊓ c ⁻¹ᵁ framesM.X k
  have heval_mul : ∀ (Y : Over S) (Uo : Y.left.Opens) (f1 f2 : Γ(Y.left, Uo))
      (z : ComplexPoint Y), z ∈ Point.overOpen Uo →
      Point.evaluate Uo (f1 * f2) z = Point.evaluate Uo f1 z * Point.evaluate Uo f2 z := by
    intro Y Uo f1 f2 z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, Point.evaluate, Point.evaluate, dite_eq_left hz',
      dite_eq_left hz', dite_eq_left hz']
    have hg : (Y.left.presheaf.germ Uo z.underlying hz') (f1 * f2) =
        (Y.left.presheaf.germ Uo z.underlying hz') f1 *
          (Y.left.presheaf.germ Uo z.underlying hz') f2 := map_mul _ _ _
    rw [hg, map_mul]
  let W0 : (U ⊗ X).left.Opens := Ω i k ⊓ Ω i' k'
  have hW0q : W0 ≤ q ⁻¹ᵁ (framesL.X i ⊓ framesL.X i') := fun z hz => ⟨hz.1.1, hz.2.1⟩
  have hW0c : W0 ≤ c ⁻¹ᵁ (framesM.X k ⊓ framesM.X k') := fun z hz => ⟨hz.1.2, hz.2.2⟩
  let gL : Γ(X.left, framesL.X i ⊓ framesL.X i') :=
    topologicalLineBundleOnPointsTransitionUnit X L.obj framesL i i'
  let gM : Γ(W.left, framesM.X k ⊓ framesM.X k') :=
    topologicalLineBundleOnPointsTransitionUnit W M.obj framesM k k'
  have hsec := contact_cover_frame_change q c L.obj M.obj αinv
    (framesL.iso i) (framesL.iso i') (framesM.iso k) (framesM.iso k') gL gM
    (topologicalLineBundleOnPointsTransitionUnit_spec X L.obj framesL i i')
    (topologicalLineBundleOnPointsTransitionUnit_spec W M.obj framesM k k')
    (uInv i k : Γ((U ⊗ X).left, Ω i k)) (uInv i' k' : Γ((U ⊗ X).left, Ω i' k'))
    (huInv i k) (huInv i' k') hW0q hW0c
  have hrW0 : rPt v x ∈ Point.overOpen W0 :=
    ⟨hrMem_gen v x i k hxi hyk, hrMem_gen v x i' k' hxi' hyk'⟩
  have hev := congrArg (fun f => Point.evaluate W0 f (rPt v x)) hsec
  rw [heval_mul (U ⊗ X) W0 _ _ (rPt v x) hrW0,
    heval_mul (U ⊗ X) W0 _ _ (rPt v x) hrW0] at hev
  have hres1 : Point.evaluate W0
      ((U ⊗ X).left.presheaf.map (homOfLE (inf_le_left : W0 ≤ Ω i k)).op
        (uInv i k : Γ((U ⊗ X).left, Ω i k))) (rPt v x) =
      Point.evaluate (Ω i k) (uInv i k : Γ((U ⊗ X).left, Ω i k)) (rPt v x) :=
    (Point.evaluate_res (inf_le_left : W0 ≤ Ω i k) _ (rPt v x) hrW0).symm
  have hres2 : Point.evaluate W0
      ((U ⊗ X).left.presheaf.map (homOfLE (inf_le_right : W0 ≤ Ω i' k')).op
        (uInv i' k' : Γ((U ⊗ X).left, Ω i' k'))) (rPt v x) =
      Point.evaluate (Ω i' k') (uInv i' k' : Γ((U ⊗ X).left, Ω i' k')) (rPt v x) :=
    (Point.evaluate_res (inf_le_right : W0 ≤ Ω i' k') _ (rPt v x) hrW0).symm
  have hresM : Point.evaluate W0 (c.appLE (framesM.X k ⊓ framesM.X k') W0 hW0c gM) (rPt v x) =
      Point.evaluate (framesM.X k ⊓ framesM.X k') gM (p v x) := by
    rw [hp_eq_cover v x, Point.evaluate_map]
    exact (Point.evaluate_res hW0c _ (rPt v x) hrW0).symm
  have hresL : Point.evaluate W0 (q.appLE (framesL.X i ⊓ framesL.X i') W0 hW0q gL) (rPt v x) =
      Point.evaluate (framesL.X i ⊓ framesL.X i') gL x := by
    conv_rhs => rw [← hrPt_snd v x]
    rw [Point.evaluate_map]
    exact (Point.evaluate_res hW0q _ (rPt v x) hrW0).symm
  dsimp only [W0, Ω] at hev hres1 hres2 hresM hresL
  rw [hres1, hres2, hresM, hresL] at hev
  rw [topologicalLineBundleOnPoints_coordChange_apply,
    topologicalLineBundleOnPoints_coordChange_apply]
  simp only [smul_eq_mul]
  calc Point.evaluate (framesM.X k ⊓ framesM.X k') gM (p v x) *
        (Point.evaluate (Ω i k) (uInv i k : Γ((U ⊗ X).left, Ω i k)) (rPt v x) * w)
      = (Point.evaluate (Ω i k) (uInv i k : Γ((U ⊗ X).left, Ω i k)) (rPt v x) *
          Point.evaluate (framesM.X k ⊓ framesM.X k') gM (p v x)) * w := by ring
    _ = (Point.evaluate (framesL.X i ⊓ framesL.X i') gL x *
          Point.evaluate (Ω i' k') (uInv i' k' : Γ((U ⊗ X).left, Ω i' k')) (rPt v x)) * w := by
        rw [hev]
    _ = Point.evaluate (Ω i' k') (uInv i' k' : Γ((U ⊗ X).left, Ω i' k')) (rPt v x) *
          (Point.evaluate (framesL.X i ⊓ framesL.X i') gL x * w) := by ring

/-- The algebraic orbit-cover isomorphism yields continuous, equivariant fibre identifications. -/
theorem contact_cover_equiv
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act L.obj)
    (A : AnalyticLineLinearization X.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ [ContinuousSMul ℂˣ (ComplexPoint X)],
    ∀ (s : ℕ) (U W : Over S)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X ⟶ W) (M : InvertibleSheaf W.left)
      (eY : ComplexPoint W ≃ₜ borelApproximation (ComplexPoint X) s),
    (∀ u x, eY (Point.map cover (CartesianMonoidalCategory.lift u x)) =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u) x) →
    ContactCoverLine X act L lin s U W coordinates cover M →
    let F := (topologicalLineBundleOnPoints X L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
    let Z := generalAnalyticLineBundle W M
    let p := fun (u : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : ComplexPoint X) =>
      eY.symm (TauCeti.BalancedProduct.mk ℂˣ u x)
    ∃ e : ∀ u x, F x ≃L[ℂ] Z.Fiber (p u x),
      Continuous (fun v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × TotalSpace ℂ F =>
        (TotalSpace.mk' ℂ (p v.1 v.2.proj) (e v.1 v.2.proj v.2.snd) : TotalSpace ℂ Z.Fiber)) ∧
      ∀ (t : ℂˣ) u x (v : F x),
        (TotalSpace.mk' ℂ (p (t • u) (t • x)) (e (t • u) (t • x) (A.lift t x v)) : TotalSpace ℂ Z.Fiber) =
          TotalSpace.mk' ℂ (p u x) (e u x v) := by
  classical
  let _ := act
  let _ : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ModObj (T₀).X (Over.mk X.hom) := act
  intro hContSMul s U W coordinates cover M eY hchart hcov
  dsimp only
  rw [generalAnalyticLineBundle_eq W M]
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let coreL := topologicalLineBundleOnPoints X L.obj framesL
  let coreM := topologicalLineBundleOnPoints W M.obj framesM
  let q := (CartesianMonoidalCategory.snd U X).left
  let c := cover.left
  let p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → ComplexPoint X → ComplexPoint W :=
    fun v x => eY.symm (TauCeti.BalancedProduct.mk ℂˣ v x)
  obtain ⟨rPt, hrPt_def⟩ : ∃ rPt : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → ComplexPoint X →
      ComplexPoint (U ⊗ X),
      ∀ v x, rPt v x = CartesianMonoidalCategory.lift (coordinates.symm v) x :=
    ⟨fun v x => CartesianMonoidalCategory.lift (coordinates.symm v) x, fun _ _ => rfl⟩
  have hp_eq_cover : ∀ v x, p v x = Point.map cover (rPt v x) := by
    intro v x
    rw [hrPt_def v x]
    have h := congrArg eY.symm (hchart (coordinates.symm v) x)
    simpa only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply] using h.symm
  have hrPt_snd : ∀ v x, Point.map (CartesianMonoidalCategory.snd U X) (rPt v x) = x := by
    intro v x
    rw [hrPt_def v x]
    show CartesianMonoidalCategory.lift (coordinates.symm v) x ≫
      CartesianMonoidalCategory.snd U X = x
    exact CartesianMonoidalCategory.lift_snd _ _
  let α := Classical.choose hcov
  let Ω : framesL.I → framesM.I → (U ⊗ X).left.Opens :=
    fun i k => q ⁻¹ᵁ framesL.X i ⊓ c ⁻¹ᵁ framesM.X k
  have huExists : ∀ (i : framesL.I) (k : framesM.I),
      ∃ u : Γ((U ⊗ X).left, Ω i k)ˣ,
        α.inv.app (Ω i k)
            (q.pullbackSectionsLE L.obj (framesL.X i) (Ω i k) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))) =
          (u : Γ((U ⊗ X).left, Ω i k)) •
            c.pullbackSectionsLE M.obj (framesM.X k) (Ω i k) inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k)) ∧
        α.hom.app (Ω i k)
            (c.pullbackSectionsLE M.obj (framesM.X k) (Ω i k) inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k))) =
          ((u⁻¹ : Γ((U ⊗ X).left, Ω i k)ˣ) : Γ((U ⊗ X).left, Ω i k)) •
            q.pullbackSectionsLE L.obj (framesL.X i) (Ω i k) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i)) :=
    fun i k => contact_cover_unit_exists q c L.obj M.obj α (framesL.iso i) (framesM.iso k)
  obtain ⟨uInv, huInv, huHom⟩ :
      ∃ uInv : ∀ (i : framesL.I) (k : framesM.I), Γ((U ⊗ X).left, Ω i k)ˣ,
        (∀ i k, α.inv.app (Ω i k)
            (q.pullbackSectionsLE L.obj (framesL.X i) (Ω i k) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))) =
          (uInv i k : Γ((U ⊗ X).left, Ω i k)) •
            c.pullbackSectionsLE M.obj (framesM.X k) (Ω i k) inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k))) ∧
        (∀ i k, α.hom.app (Ω i k)
            (c.pullbackSectionsLE M.obj (framesM.X k) (Ω i k) inf_le_right
              (Scheme.Modules.trivializationGenerator M.obj (framesM.iso k))) =
          (((uInv i k)⁻¹ : Γ((U ⊗ X).left, Ω i k)ˣ) : Γ((U ⊗ X).left, Ω i k)) •
            q.pullbackSectionsLE L.obj (framesL.X i) (Ω i k) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))) := by
    choose uInv huInv huHom using huExists
    exact ⟨uInv, huInv, huHom⟩
  have heval_ne : ∀ (Y : Over S) (Uo : Y.left.Opens) (f : Γ(Y.left, Uo)), IsUnit f →
      ∀ (z : ComplexPoint Y), z ∈ Point.overOpen Uo → Point.evaluate Uo f z ≠ 0 := by
    intro Y Uo f hf z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, dite_eq_left hz']
    exact IsUnit.ne_zero (IsUnit.map (ConcreteCategory.hom z.stalkHom)
      (IsUnit.map (ConcreteCategory.hom (Y.left.presheaf.germ Uo z.underlying hz')) hf))
  have hmemL : ∀ x : ComplexPoint X, x ∈ Point.overOpen (framesL.X (coreL.indexAt x)) := by
    intro x
    rw [← topologicalLineBundleOnPoints_baseSet X L.obj framesL]
    exact coreL.mem_baseSet_at x
  have hmemM : ∀ y : ComplexPoint W, y ∈ Point.overOpen (framesM.X (coreM.indexAt y)) := by
    intro y
    rw [← topologicalLineBundleOnPoints_baseSet W M.obj framesM]
    exact coreM.mem_baseSet_at y
  have hrMem_gen : ∀ v x (i : framesL.I) (k : framesM.I),
      x ∈ Point.overOpen (framesL.X i) → p v x ∈ Point.overOpen (framesM.X k) →
      rPt v x ∈ Point.overOpen (Ω i k) := by
    intro v x i k hx hy
    have h1 : q (rPt v x).underlying ∈ framesL.X i := by
      have h := (Point.underlying_map (CartesianMonoidalCategory.snd U X) (rPt v x)).symm
      rw [hrPt_snd v x] at h
      change (CartesianMonoidalCategory.snd U X).left (rPt v x).underlying ∈ framesL.X i
      rw [h]
      exact hx
    have h2 : c (rPt v x).underlying ∈ framesM.X k := by
      have h := (Point.underlying_map cover (rPt v x)).symm
      rw [← hp_eq_cover v x] at h
      change cover.left (rPt v x).underlying ∈ framesM.X k
      rw [h]
      exact hy
    exact ⟨h1, h2⟩
  let E : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → ComplexPoint X → ℂ := fun v x =>
    Point.evaluate (Ω (coreL.indexAt x) (coreM.indexAt (p v x)))
      ((uInv (coreL.indexAt x) (coreM.indexAt (p v x)) :
        Γ((U ⊗ X).left, Ω (coreL.indexAt x) (coreM.indexAt (p v x)))))
      (rPt v x)
  have hE_ne : ∀ v x, E v x ≠ 0 := fun v x =>
    heval_ne (U ⊗ X) _ _ (Units.isUnit _) (rPt v x)
      (hrMem_gen v x _ _ (hmemL x) (hmemM (p v x)))
  let scaleEquiv : ∀ (a : ℂ), a ≠ 0 → (ℂ ≃L[ℂ] ℂ) := fun a ha =>
    ContinuousLinearEquiv.ofContinuousLinearMap
      (a • ContinuousLinearMap.id ℂ ℂ)
      (a⁻¹ • ContinuousLinearMap.id ℂ ℂ)
      (by
        apply ContinuousLinearMap.ext
        intro w
        change a * (a⁻¹ * w) = w
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      (by
        apply ContinuousLinearMap.ext
        intro w
        change a⁻¹ * (a * w) = w
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul])
  obtain ⟨e, he_apply⟩ : ∃ e : ∀ v x, coreL.Fiber x ≃L[ℂ] coreM.Fiber (p v x),
      ∀ v x (w : ℂ), e v x w = E v x * w :=
    ⟨fun v x => scaleEquiv (E v x) (hE_ne v x), fun v x w => by
      have hcoe : ⇑(scaleEquiv (E v x) (hE_ne v x)) = ⇑(E v x • ContinuousLinearMap.id ℂ ℂ) :=
        ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _
      exact congrFun hcoe w⟩
  have hframe_coord := contact_cover_frame_coord U X W L M cover α.inv p rPt hp_eq_cover
    hrPt_snd uInv huInv hrMem_gen
  have hrPt_cont : Continuous
      (fun z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X => rPt z.1 z.2) := by
    have hfun : (fun z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X =>
          rPt z.1 z.2) =
        (fun z : ComplexPoint U × ComplexPoint X =>
          (CartesianMonoidalCategory.lift z.1 z.2 : ComplexPoint (U ⊗ X))) ∘
          (fun z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X =>
            (coordinates.symm z.1, z.2)) := by
      funext z
      exact hrPt_def z.1 z.2
    rw [hfun]
    exact (contact_cover_lift_continuous U X).comp
      ((coordinates.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have hp_cont : Continuous
      (fun z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X => p z.1 z.2) := by
    have hfun : (fun z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X =>
          p z.1 z.2) =
        (fun z => Point.map cover (rPt z.1 z.2)) := by
      funext z
      exact hp_eq_cover z.1 z.2
    rw [hfun]
    exact (Point.continuous_map cover).comp hrPt_cont
  refine ⟨e,
    contact_cover_continuous X W (U ⊗ X) L.obj M.obj framesL framesM p rPt hrPt_cont hp_cont
      Ω (fun i k => (uInv i k : Γ((U ⊗ X).left, Ω i k))) hrMem_gen e he_apply hframe_coord,
    contact_cover_equivariant X act L lin A s U W coordinates cover M p rPt hrPt_def
      hp_eq_cover hcov uInv huHom hrMem_gen e he_apply⟩

end HodgeAtoms
