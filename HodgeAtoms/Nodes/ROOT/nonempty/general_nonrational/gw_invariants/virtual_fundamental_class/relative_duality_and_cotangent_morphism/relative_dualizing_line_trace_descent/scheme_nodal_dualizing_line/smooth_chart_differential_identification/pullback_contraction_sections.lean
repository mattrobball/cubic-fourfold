module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_pullback_wedge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_sheaf_contraction_on_wedge"]
theorem pullback_sheaf_contraction_on_wedge {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N Q E : Y.Modules) (w : N ⊗ Q ≅ E) (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (x : Γ(N,U)) (y : Γ(Q,U)) (ψ : Γ((ihom N).obj (𝟙_ Y.Modules), U)) :
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    let G := Scheme.Modules.pullback f
    let μN := Functor.Monoidal.μIso G N Q
    let μE := Functor.Monoidal.μIso G E D
    (G.map σ).app V (μE.hom.app V
      (Scheme.Modules.tmulRight (G.obj E) (f.pullbackSectionsLE D U V hV ψ)
        ((G.map w.hom).app V (μN.hom.app V
          (Scheme.Modules.tmulRight (G.obj N) (f.pullbackSectionsLE Q U V hV y)
            (f.pullbackSectionsLE N U V hV x)))))) =
      f.pullbackSectionsLE Q U V hV ((ρ_ Q).hom.app U (Scheme.Modules.tmulRight Q
        (((ihom.ev N).app (𝟙_ Y.Modules)).app U (Scheme.Modules.tmulRight N ψ x)) y)) := by
  intro D σ G μN μE
  erw [pullback_mu_tmul f N Q U V hV x y]
  erw [Scheme.Hom.pullbackSectionsLE_naturality]
  erw [pullback_mu_tmul f E D U V hV (w.hom.app U (Scheme.Modules.tmulRight N y x)) ψ]
  erw [Scheme.Hom.pullbackSectionsLE_naturality]
  rw [sheaf_contraction_on_wedge N Q E w U x y ψ]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_dual_eval_sections"]
theorem pullback_dual_eval_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : Y.Modules) (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (x : Γ(N,U)) (ψ : Γ((ihom N).obj (𝟙_ Y.Modules), U)) :
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let G := Scheme.Modules.pullback f
    let c := (G.ihomComparison N).app (𝟙_ Y.Modules) ≫
      (ihom (G.obj N)).map (Functor.OplaxMonoidal.η G)
    ((ihom.ev (G.obj N)).app (𝟙_ X.Modules)).app V
      (Scheme.Modules.tmulRight (G.obj N) (c.app V (f.pullbackSectionsLE D U V hV ψ))
        (f.pullbackSectionsLE N U V hV x)) =
      (Functor.OplaxMonoidal.η G).app V
        (f.pullbackSectionsLE (𝟙_ Y.Modules) U V hV
          (((ihom.ev N).app (𝟙_ Y.Modules)).app U (Scheme.Modules.tmulRight N ψ x))) := by
  intro D G c
  have h0 : (G.obj N ◁ c) ≫ (ihom.ev (G.obj N)).app (𝟙_ X.Modules) =
      Functor.LaxMonoidal.μ G N D ≫ G.map ((ihom.ev N).app (𝟙_ Y.Modules)) ≫
        Functor.OplaxMonoidal.η G := by
    exact Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev G N
  let t := Scheme.Modules.tmulRight (G.obj N) (f.pullbackSectionsLE D U V hV ψ)
    (f.pullbackSectionsLE N U V hV x)
  have hT : (G.obj N ◁ c).app V t =
      Scheme.Modules.tmulRight (G.obj N) (c.app V (f.pullbackSectionsLE D U V hV ψ))
        (f.pullbackSectionsLE N U V hV x) := by
    dsimp only [t]
    rw [← MonoidalCategory.id_tensorHom]
    erw [sheafTensorHom_app_tmulRight V (𝟙 (G.obj N)) c _ _]
    simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hμ : (Functor.LaxMonoidal.μ G N D).app V t =
      f.pullbackSectionsLE (N ⊗ D) U V hV (Scheme.Modules.tmulRight N ψ x) :=
    pullback_mu_tmul f N D U V hV x ψ
  have hn : (G.map ((ihom.ev N).app (𝟙_ Y.Modules))).app V
      (f.pullbackSectionsLE (N ⊗ D) U V hV (Scheme.Modules.tmulRight N ψ x)) =
      f.pullbackSectionsLE (𝟙_ Y.Modules) U V hV
        (((ihom.ev N).app (𝟙_ Y.Modules)).app U (Scheme.Modules.tmulRight N ψ x)) :=
    Scheme.Hom.pullbackSectionsLE_naturality f (N ⊗ D) U V hV
      ((ihom.ev N).app (𝟙_ Y.Modules)) (Scheme.Modules.tmulRight N ψ x)
  have hs := congrArg (fun k : G.obj N ⊗ G.obj D ⟶ 𝟙_ X.Modules => k.app V t) h0
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hs
  calc
    _ = ((ihom.ev (G.obj N)).app (𝟙_ X.Modules)).app V ((G.obj N ◁ c).app V t) :=
      congrArg (((ihom.ev (G.obj N)).app (𝟙_ X.Modules)).app V) hT.symm
    _ = (Functor.OplaxMonoidal.η G).app V
        ((G.map ((ihom.ev N).app (𝟙_ Y.Modules))).app V ((Functor.LaxMonoidal.μ G N D).app V t)) := hs
    _ = (Functor.OplaxMonoidal.η G).app V
        ((G.map ((ihom.ev N).app (𝟙_ Y.Modules))).app V
          (f.pullbackSectionsLE (N ⊗ D) U V hV (Scheme.Modules.tmulRight N ψ x))) :=
      congrArg (fun a => (Functor.OplaxMonoidal.η G).app V
        ((G.map ((ihom.ev N).app (𝟙_ Y.Modules))).app V a)) hμ
    _ = _ := congrArg ((Functor.OplaxMonoidal.η G).app V) hn

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_rightUnitor_tmul_sections"]
theorem pullback_rightUnitor_tmul_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Q : Y.Modules) (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (r : Γ(𝟙_ Y.Modules,U)) (y : Γ(Q,U)) :
    let G := Scheme.Modules.pullback f
    f.pullbackSectionsLE Q U V hV ((ρ_ Q).hom.app U (Scheme.Modules.tmulRight Q r y)) =
    (ρ_ (G.obj Q)).hom.app V (Scheme.Modules.tmulRight (G.obj Q)
      ((Functor.OplaxMonoidal.η G).app V (f.pullbackSectionsLE (𝟙_ Y.Modules) U V hV r))
      (f.pullbackSectionsLE Q U V hV y)) := by
  intro G
  rw [Scheme.Modules.rightUnitor_hom_app_tmulRight]
  rw [map_smulₛₗ]
  rw [Scheme.Modules.rightUnitor_hom_app_tmulRight]
  rw [Scheme.Modules.pullback_η, pullbackObjUnitIso_pullbackSectionsLE]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_contraction_eval"]
theorem pullback_contraction_eval {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N Q E : Y.Modules) (w : N ⊗ Q ≅ E) (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (x : Γ(N,U)) (y : Γ(Q,U)) (ψ : Γ((ihom N).obj (𝟙_ Y.Modules), U)) :
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    let G := Scheme.Modules.pullback f
    let μN := Functor.Monoidal.μIso G N Q
    let μE := Functor.Monoidal.μIso G E D
    let c := (G.ihomComparison N).app (𝟙_ Y.Modules) ≫
      (ihom (G.obj N)).map (Functor.OplaxMonoidal.η G)
    (G.map σ).app V (μE.hom.app V
      (Scheme.Modules.tmulRight (G.obj E) (f.pullbackSectionsLE D U V hV ψ)
        ((G.map w.hom).app V (μN.hom.app V
          (Scheme.Modules.tmulRight (G.obj N) (f.pullbackSectionsLE Q U V hV y)
            (f.pullbackSectionsLE N U V hV x)))))) =
      (ρ_ (G.obj Q)).hom.app V (Scheme.Modules.tmulRight (G.obj Q)
        (((ihom.ev (G.obj N)).app (𝟙_ X.Modules)).app V
          (Scheme.Modules.tmulRight (G.obj N) (c.app V (f.pullbackSectionsLE D U V hV ψ))
            (f.pullbackSectionsLE N U V hV x)))
        (f.pullbackSectionsLE Q U V hV y)) := by
  intro D σ G μN μE c
  have hσ := pullback_sheaf_contraction_on_wedge f N Q E w U V hV x y ψ
  let r : Γ(𝟙_ Y.Modules, U) := ((ihom.ev N).app (𝟙_ Y.Modules)).app U
    (Scheme.Modules.tmulRight N ψ x)
  have hr := pullback_rightUnitor_tmul_sections f Q U V hV r y
  have he := pullback_dual_eval_sections f N U V hV x ψ
  have hc := congrArg (fun z => (ρ_ (G.obj Q)).hom.app V
    (Scheme.Modules.tmulRight (G.obj Q) z (f.pullbackSectionsLE Q U V hV y))) he.symm
  exact hσ.trans (hr.trans hc)
end HodgeAtoms
