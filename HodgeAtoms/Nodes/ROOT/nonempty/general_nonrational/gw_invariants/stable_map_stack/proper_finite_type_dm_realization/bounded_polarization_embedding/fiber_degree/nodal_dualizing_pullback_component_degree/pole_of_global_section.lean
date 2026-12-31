module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `n` be a global section of the determinant line of a chart `A` of a nodal curve and `m` the
corresponding section of the dualizing line. If on an étale chart `B` over `A` in the smooth locus
the pullback of `n` multiplied by a function `x` is `ε dx`, then the same holds for every multiple
of `m` over every open subset. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.pole_of_global_section"]
theorem pole_of_pole_on_global_section {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A B : LCICurveChart f)
    (g : B.W ⟶ A.W) [Etale g] (h : g ≫ A.e = B.e)
    (σ : Line[B] ≅ (schemeDifferentialPair (B.e ≫ f)).1)
    (n : Γ(Line[A], ⊤)) (x ε : Γ(B.W, ⊤))
    (hQ : x • σ.hom.app ⊤ ((local_orientation_comparison_exists f A B g h).exists.choose.hom.app ⊤
      (g.pullbackSectionsLE Line[A] ⊤ ⊤ le_top n)) =
        ε • (schemeDifferentialPair (B.e ≫ f)).2.d x)
    (U : C.Opens) (V : A.W.Opens) (hV : V ≤ A.e ⁻¹ᵁ U) (V' : B.W.Opens)
    (hV' : V' ≤ g ⁻¹ᵁ V) (hU : V' ≤ B.e ⁻¹ᵁ U)
    (s : Γ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).1.obj, U))
    (c : Γ(A.W, V))
    (hs : A.e.pullbackSectionsLE _ U V hV s = c • ((Scheme.Modules.pullback A.e).obj
      (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).1.obj).presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op
          (((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 A).inv.app ⊤ n)) :
    B.W.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op x •
        ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 B ≪≫ σ).hom.app V'
          (B.e.pullbackSectionsLE _ U V' hU s) =
      (B.W.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op ε * g.appLE V V' hV' c) •
        (schemeDifferentialPair (B.e ≫ f)).2.d
          (B.W.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op x) := by
  let L := (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).1.obj
  let φA : (Scheme.Modules.pullback A.e).obj L ≅ Line[A] :=
    (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 A
  let φB : (Scheme.Modules.pullback B.e).obj L ≅ Line[B] :=
    (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 B
  let ΩB : B.W.Modules := (schemeDifferentialPair (B.e ≫ f)).1
  let σB : Line[B] ≅ ΩB := σ
  let θ : (Scheme.Modules.pullback g).obj Line[A] ≅ Line[B] :=
    (local_orientation_comparison_exists f A B g h).exists.choose
  let τ : (Scheme.Modules.pullback g).obj Line[A] ⟶ ΩB := θ.hom ≫ σB.hom
  have hc : (Scheme.Modules.pullback g).map φA.hom ≫ θ.hom =
      (Scheme.Modules.pullbackComp g A.e).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom :=
    congrArg Iso.hom ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.2 A B g h)
  have key : (Scheme.Modules.pullback g).map φA.hom ≫ τ =
      (Scheme.Modules.pullbackComp g A.e).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom ≫ σB.hom :=
    calc (Scheme.Modules.pullback g).map φA.hom ≫ θ.hom ≫ σB.hom
        = ((Scheme.Modules.pullback g).map φA.hom ≫ θ.hom) ≫ σB.hom :=
          (Category.assoc _ _ _).symm
      _ = ((Scheme.Modules.pullbackComp g A.e).hom.app L ≫
            (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom) ≫ σB.hom :=
          congrArg (fun t => t ≫ σB.hom) hc
      _ = _ := (Category.assoc _ _ _).trans (congrArg
          (fun t => (Scheme.Modules.pullbackComp g A.e).hom.app L ≫ t) (Category.assoc _ _ _))
  let y := A.e.pullbackSectionsLE L U V hV s
  have h₁ := congrArg (fun m => m.app V' (g.pullbackSectionsLE _ V V' hV' y)) key
  have h₂ : ((Scheme.Modules.pullback g).map φA.hom).app V'
      (g.pullbackSectionsLE _ V V' hV' y) = g.pullbackSectionsLE _ V V' hV' (φA.hom.app V y) :=
    g.pullbackSectionsLE_naturality _ V V' hV' φA.hom y
  have h₃ : ((Scheme.Modules.pullbackComp g A.e).hom.app L).app V'
      (g.pullbackSectionsLE _ V V' hV' y) = (g ≫ A.e).pullbackSectionsLE L U V'
        (hV'.trans fun _ hx => hV hx) s :=
    Scheme.Hom.pullbackSectionsLE_comp_hom A.e L U g V hV hV' s
  have h₄ : ((Scheme.Modules.pullbackCongr h).hom.app L).app V'
      ((g ≫ A.e).pullbackSectionsLE L U V' (hV'.trans fun _ hx => hV hx) s) =
        B.e.pullbackSectionsLE L U V' hU s :=
    Scheme.Hom.pullbackSectionsLE_congr (g ≫ A.e) L U V' _ h s
  have hτ : (φB.hom ≫ σB.hom).app V' (B.e.pullbackSectionsLE L U V' hU s) =
      τ.app V' (g.pullbackSectionsLE _ V V' hV' (φA.hom.app V y)) :=
    calc (φB.hom ≫ σB.hom).app V' (B.e.pullbackSectionsLE L U V' hU s)
        = (φB.hom ≫ σB.hom).app V' (((Scheme.Modules.pullbackCongr h).hom.app L).app V'
            (((Scheme.Modules.pullbackComp g A.e).hom.app L).app V'
              (g.pullbackSectionsLE _ V V' hV' y))) := by rw [h₃, h₄]
      _ = τ.app V' (((Scheme.Modules.pullback g).map φA.hom).app V'
            (g.pullbackSectionsLE _ V V' hV' y)) := h₁.symm
      _ = _ := congrArg (τ.app V') h₂
  let iV : V ⟶ ⊤ := homOfLE le_top
  let iV' : V' ⟶ ⊤ := homOfLE le_top
  have hnatφ : φA.hom.app V (((Scheme.Modules.pullback A.e).obj L).presheaf.map iV.op
      (φA.inv.app ⊤ n)) = Line[A].presheaf.map iV.op n := by
    have hn := PresheafOfModules.naturality_apply φA.hom.val iV.op (φA.inv.app ⊤ n)
    refine hn.trans (congrArg (Line[A].presheaf.map iV.op) ?_)
    exact congrArg (fun m : Line[A] ⟶ Line[A] => m.app ⊤ n) φA.inv_hom_id
  have hy : φA.hom.app V y = c • Line[A].presheaf.map iV.op n :=
    (congrArg (φA.hom.app V) hs).trans
      ((Scheme.Modules.Hom.app_smul φA.hom c _).trans (congrArg (fun t => c • t) hnatφ))
  have hpull : g.pullbackSectionsLE Line[A] V V' hV' (φA.hom.app V y) =
      g.appLE V V' hV' c • ((Scheme.Modules.pullback g).obj Line[A]).presheaf.map iV'.op
        (g.pullbackSectionsLE Line[A] ⊤ ⊤ le_top n) := by
    rw [hy, map_smulₛₗ, Scheme.Hom.pullbackSectionsLE_map,
      Scheme.Hom.presheaf_map_pullbackSectionsLE]
  let w : Γ(ΩB, ⊤) := τ.app ⊤ (g.pullbackSectionsLE Line[A] ⊤ ⊤ le_top n)
  have hw : x • w = ε • (schemeDifferentialPair (B.e ≫ f)).2.d x := hQ
  have hnatτ : τ.app V' (((Scheme.Modules.pullback g).obj Line[A]).presheaf.map iV'.op
      (g.pullbackSectionsLE Line[A] ⊤ ⊤ le_top n)) = ΩB.presheaf.map iV'.op w :=
    PresheafOfModules.naturality_apply τ.val iV'.op _
  have hd : (schemeDifferentialPair (B.e ≫ f)).2.d (B.W.presheaf.map iV'.op x) =
      ΩB.presheaf.map iV'.op ((schemeDifferentialPair (B.e ≫ f)).2.d x) :=
    (schemeDifferentialPair (B.e ≫ f)).2.d_map iV'.op x
  have hw' : B.W.presheaf.map iV'.op x • ΩB.presheaf.map iV'.op w =
      B.W.presheaf.map iV'.op ε • ΩB.presheaf.map iV'.op
        ((schemeDifferentialPair (B.e ≫ f)).2.d x) :=
    (Scheme.Modules.map_smul ΩB iV' x w).symm.trans
      ((congrArg (ΩB.presheaf.map iV'.op) hw).trans (Scheme.Modules.map_smul ΩB iV' ε _))
  have hfin : (φB.hom ≫ σB.hom).app V' (B.e.pullbackSectionsLE L U V' hU s) =
      g.appLE V V' hV' c • ΩB.presheaf.map iV'.op w := by
    rw [hτ, hpull, Scheme.Modules.Hom.app_smul, hnatτ]
  change B.W.presheaf.map iV'.op x • (φB.hom ≫ σB.hom).app V'
      (B.e.pullbackSectionsLE L U V' hU s) =
    (B.W.presheaf.map iV'.op ε * g.appLE V V' hV' c) •
      (schemeDifferentialPair (B.e ≫ f)).2.d (B.W.presheaf.map iV'.op x)
  let x' := B.W.presheaf.map iV'.op x
  let ε' := B.W.presheaf.map iV'.op ε
  let c' := g.appLE V V' hV' c
  let dx : Γ(ΩB, ⊤) := (schemeDifferentialPair (B.e ≫ f)).2.d x
  calc x' • (φB.hom ≫ σB.hom).app V' (B.e.pullbackSectionsLE L U V' hU s)
      = x' • c' • ΩB.presheaf.map iV'.op w := congrArg (fun z => x' • z) hfin
    _ = c' • x' • ΩB.presheaf.map iV'.op w := smul_comm _ _ _
    _ = c' • ε' • ΩB.presheaf.map iV'.op dx := congrArg (fun z => c' • z) hw'
    _ = (c' * ε') • ΩB.presheaf.map iV'.op dx := smul_smul _ _ _
    _ = (ε' * c') • ΩB.presheaf.map iV'.op dx :=
        congrArg (fun z => z • ΩB.presheaf.map iV'.op dx) (mul_comm c' ε')
    _ = _ := congrArg (fun z : Γ(ΩB, V') => (ε' * c') • z) hd.symm

end HodgeAtoms
