module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "pback" => Scheme.Modules.pullback

private theorem pullbackUnitWeight {P S0 : Scheme.{u}} (m : P ⟶ S0) (C : S0.Modules)
    (v : 𝟙_ S0.Modules ⟶ C) (N Q : P.Modules) (ψ₁ ψ₂ : (pback m).obj C ⟶ N) (e : Q ⟶ N)
    (r : Γ(P, ⊤)) (y : Γ((pback m).obj C, ⊤))
    (hy : m.pullbackSections C ⊤ (Scheme.Modules.Hom.app v ⊤ (1 : Γ(S0, ⊤))) = y)
    (a b : Γ(Q, ⊤)) (h₁ : Scheme.Modules.Hom.app ψ₁ ⊤ y = Scheme.Modules.Hom.app e ⊤ a)
    (h₂ : Scheme.Modules.Hom.app ψ₂ ⊤ y = Scheme.Modules.Hom.app e ⊤ b) (hab : a = r • b) :
    (pback m).map v ≫ ψ₁ =
      ((pback m).map v ≫ ψ₂) ≫ Scheme.Modules.globalSectionsSmul N r := by
  have key : ∀ (ψ : (pback m).obj C ⟶ N),
      Scheme.Modules.unitHomEquivTop N
          ((Scheme.Modules.pullbackObjUnitIso m).inv ≫ (pback m).map v ≫ ψ) =
        Scheme.Modules.Hom.app ψ ⊤ y := by
    intro ψ
    have e1 : (Scheme.Modules.pullbackObjUnitIso m).inv.app ⊤ (1 : Γ(P, ⊤)) =
        m.pullbackSections (𝟙_ S0.Modules) ⊤ (1 : Γ(S0, ⊤)) :=
      Scheme.Hom.pullbackObjUnitIso_inv_app_one m
    have e2 : ((pback m).map v).app ⊤
          (m.pullbackSections (𝟙_ S0.Modules) ⊤ (1 : Γ(S0, ⊤))) = y :=
      (Scheme.Hom.pullbackSections_naturality m _ ⊤ v (1 : Γ(S0, ⊤))).trans hy
    refine (Scheme.Modules.unitHomEquivTop_apply _ _).trans ?_
    exact congrArg (fun t => Scheme.Modules.Hom.app ψ ⊤ t)
      ((congrArg (fun t => Scheme.Modules.Hom.app ((pback m).map v) ⊤ t) e1).trans e2)
  rw [Category.assoc]
  refine (cancel_epi (Scheme.Modules.pullbackObjUnitIso m).inv).1 ?_
  apply (Scheme.Modules.unitHomEquivTop N).injective
  refine (key ψ₁).trans (Eq.trans ?_
    (key (ψ₂ ≫ Scheme.Modules.globalSectionsSmul N r)).symm)
  have e3 : Scheme.Modules.Hom.app ψ₁ ⊤ y = r • Scheme.Modules.Hom.app ψ₂ ⊤ y := by
    rw [h₁, h₂, hab]
    exact Scheme.Modules.Hom.app_smul e r b
  exact e3.trans (Scheme.Modules.globalSectionsSmul_app_top_apply N r _).symm

/-- Two conormal maps of squares over the same closed immersion differ by a weight on the class of
a section whose two pullbacks differ by that weight. -/
theorem conormalSquareMap_weight {P W' S0 L1 : Scheme.{u}}
    {j' : P ⟶ W'} {z : S0 ⟶ L1} [IsClosedImmersion j'] [IsClosedImmersion z]
    {m : P ⟶ S0} {γa γq : W' ⟶ L1} (ca : j' ≫ γa = m ≫ z) (cq : j' ≫ γq = m ≫ z)
    (U0 : L1.Opens) (g : Γ(z.ker.sheaf, U0)) (hz : ⊤ ≤ z ⁻¹ᵁ U0)
    (v : 𝟙_ S0.Modules ⟶ z.conormal.obj)
    (hv : Scheme.Modules.Hom.app v ⊤ (1 : Γ(S0, ⊤)) =
      Scheme.Modules.Hom.app z.conormalObjIsoPullbackKer.inv ⊤
        (z.pullbackSectionsLE z.ker.sheaf U0 ⊤ hz g))
    (w : Γ(W', ⊤)) (hle : γq ⁻¹ᵁ U0 ≤ γa ⁻¹ᵁ U0)
    (hw : (γa.appLE U0 (γq ⁻¹ᵁ U0) hle).hom ((z.ker.sheafι.val.app (Opposite.op U0)).hom g) =
      W'.presheaf.map (γq ⁻¹ᵁ U0).leTop.op w *
        (γq.appLE U0 (γq ⁻¹ᵁ U0) le_rfl).hom ((z.ker.sheafι.val.app (Opposite.op U0)).hom g)) :
    (pback m).map v ≫ Stack.conormalSquareMap ca =
      ((pback m).map v ≫ Stack.conormalSquareMap cq) ≫
        Scheme.Modules.globalSectionsSmul j'.conormal.obj (j'.appTop w) := by
  have hm : ⊤ ≤ m ⁻¹ᵁ (z ⁻¹ᵁ U0) := fun x _ => hz (show m x ∈ (⊤ : S0.Opens) from trivial)
  have hj : ⊤ ≤ j' ⁻¹ᵁ (γq ⁻¹ᵁ U0) := by
    change ⊤ ≤ (j' ≫ γq) ⁻¹ᵁ U0
    rw [cq]
    exact hm
  obtain ⟨gq, hgq⟩ := exists_idealSection_appLE cq U0 g
  obtain ⟨ga0, hga0⟩ := exists_idealSection_appLE ca U0 g
  let ga : Γ(j'.ker.sheaf, γq ⁻¹ᵁ U0) := j'.ker.sheaf.presheaf.map (homOfLE hle).op ga0
  have hga : (j'.ker.sheafι.val.app (Opposite.op (γq ⁻¹ᵁ U0))).hom ga =
      (γa.appLE U0 (γq ⁻¹ᵁ U0) hle).hom ((z.ker.sheafι.val.app (Opposite.op U0)).hom g) := by
    change Scheme.Modules.Hom.app j'.ker.sheafι _ ga = _
    simp only [ga]
    rw [Scheme.IdealSheafData.sheafι_app_map]
    have h1 : Scheme.Modules.Hom.app j'.ker.sheafι (γa ⁻¹ᵁ U0) ga0 =
        (γa.appLE U0 (γa ⁻¹ᵁ U0) le_rfl).hom ((z.ker.sheafι.val.app (Opposite.op U0)).hom g) :=
      hga0
    rw [h1]
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map γa (U := U0) le_rfl
      (homOfLE hle).op) _
  have hsmul : ga = W'.presheaf.map (γq ⁻¹ᵁ U0).leTop.op w • gq := by
    apply j'.ker.sheafι_app_injective (γq ⁻¹ᵁ U0)
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul j'.ker.sheafι
      (W'.presheaf.map (γq ⁻¹ᵁ U0).leTop.op w) gq).symm
    exact hga.trans (hw.trans (congrArg
      (fun t => W'.presheaf.map (γq ⁻¹ᵁ U0).leTop.op w * t) hgq.symm))
  let s := Scheme.Modules.Hom.app z.conormalObjIsoPullbackKer.inv (z ⁻¹ᵁ U0)
    (z.pullbackSections z.ker.sheaf U0 g)
  let y := m.pullbackSectionsLE z.conormal.obj (z ⁻¹ᵁ U0) ⊤ hm s
  have hy : m.pullbackSections z.conormal.obj ⊤
      (Scheme.Modules.Hom.app v ⊤ (1 : Γ(S0, ⊤))) = y := by
    have h1 : Scheme.Modules.Hom.app v ⊤ (1 : Γ(S0, ⊤)) =
        (Scheme.Modules.presheaf z.conormal.obj).map (homOfLE hz).op s := by
      rw [hv]
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.Hom.naturality_apply]
    rw [h1]
    exact (Scheme.Hom.pullbackSectionsLE_self m z.conormal.obj ⊤ _).symm.trans
      (Scheme.Hom.pullbackSectionsLE_map m z.conormal.obj (z ⁻¹ᵁ U0) ⊤ hm (homOfLE hz)
        le_rfl s)
  have hfa := conormalSquareMap_app_pullbackSectionsLE ca U0 (γq ⁻¹ᵁ U0) hle g ga hga ⊤ hm hj
  have hfq := conormalSquareMap_app_pullbackSectionsLE cq U0 (γq ⁻¹ᵁ U0) le_rfl g gq hgq ⊤ hm hj
  have h2 : j'.pullbackSectionsLE j'.ker.sheaf (γq ⁻¹ᵁ U0) ⊤ hj ga =
      j'.appTop w • j'.pullbackSectionsLE j'.ker.sheaf (γq ⁻¹ᵁ U0) ⊤ hj gq := by
    rw [hsmul, LinearMap.map_smulₛₗ]
    congr 1
    have h3 : W'.presheaf.map (γq ⁻¹ᵁ U0).leTop.op ≫ j'.appLE (γq ⁻¹ᵁ U0) ⊤ hj =
        j'.appTop := by
      rw [Scheme.Hom.map_appLE]
      exact Scheme.Hom.appLE_eq_app j'
    exact ConcreteCategory.congr_hom h3 w
  exact pullbackUnitWeight m z.conormal.obj v j'.conormal.obj _
    (Stack.conormalSquareMap ca) (Stack.conormalSquareMap cq)
    j'.conormalObjIsoPullbackKer.inv (j'.appTop w) y hy _ _ hfa hfq h2

end HodgeAtoms
