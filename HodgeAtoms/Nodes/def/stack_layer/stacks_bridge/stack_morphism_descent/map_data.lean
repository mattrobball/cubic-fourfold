module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_indep
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSubcategorySheaf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Morphism descent data along a smooth atlas: given the object descent data, an assignment
`pmap` of morphisms of `𝒴` to morphisms of `𝒳` whose pullbacks to any common refinement of
the two chosen covers are the composite of the pulled-back descent identifications, `θ` of
the comparison isomorphism for the morphism, and the inverse pulled-back identification.
Step of `def.stack_layer.stacks_bridge.stack_morphism_descent`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data"]
theorem exists_atlasDescentMap {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂)
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ A.U)
    (cε : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (A.map.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)
    (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
        (ψ.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))
    (hdata : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Etale (ce x) ∧ Surjective (ce x) ∧ 𝒴.str (pobj x) = 𝒳.str x ∧
      ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
        atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
            atlasBetaHom A ψ (ce x) (cα x).hom f₂) :
    ∃ pmap : ∀ ⦃T : Scheme.{u}⦄
        {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))},
        (x₁ ⟶ x₂) → (pobj x₁ ⟶ pobj x₂),
      ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
        (φ : x₁ ⟶ x₂) {W : Scheme.{u}} (π₁ : W ⟶ cov x₁) (π₂ : W ⟶ cov x₂)
        (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂),
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (pmap φ) =
          atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
            (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) := by
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have hex : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂), ∃ m : pobj x₁ ⟶ pobj x₂,
      ∀ {W : Scheme.{u}} (π₁ : W ⟶ cov x₁) (π₂ : W ⟶ cov x₂)
        (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂),
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map m =
          atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
            (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) := by
    intro T x₁ x₂ φ
    classical
    let W₀ : Scheme.{u} := Limits.pullback (ce x₁) (ce x₂)
    let π₁₀ : W₀ ⟶ cov x₁ := Limits.pullback.fst (ce x₁) (ce x₂)
    let π₂₀ : W₀ ⟶ cov x₂ := Limits.pullback.snd (ce x₁) (ce x₂)
    have hW₀ : π₁₀ ≫ ce x₁ = π₂₀ ≫ ce x₂ := Limits.pullback.condition
    haveI : Etale (ce x₁) := (hdata x₁).1
    haveI : Etale (ce x₂) := (hdata x₂).1
    haveI : Surjective (ce x₁) := (hdata x₁).2.1
    haveI : Surjective (ce x₂) := (hdata x₂).2.1
    let loc : (𝒴.X.toSchPseudofunctor.map (π₁₀ ≫ ce x₁).op.toLoc).toFunctor.obj (pobj x₁) ⟶
        (𝒴.X.toSchPseudofunctor.map (π₁₀ ≫ ce x₁).op.toLoc).toFunctor.obj (pobj x₂) :=
      atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁₀ ≫
        (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁₀ π₂₀
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁₀.op.toLoc (π₁₀ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W₀ ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
            (𝒳.X.toSchPseudofunctor.map (π₂₀ ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂₀.op.toLoc (π₂₀ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂₀.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂₀.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂₀.op.toLoc
            (π₂₀ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W₀ ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm)
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => W₀) (fun _ => π₁₀ ≫ ce x₁) ∈
        Scheme.fppfTopology T := by
      haveI : Etale π₁₀ := inferInstance
      haveI : Surjective π₁₀ := inferInstance
      haveI : Etale (π₁₀ ≫ ce x₁) := inferInstance
      haveI : Surjective (π₁₀ ≫ ce x₁) := inferInstance
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage (π₁₀ ≫ ce x₁))
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    have hP : Presieve.IsSheaf (Scheme.fppfTopology.over T)
        (𝒴.X.toSchPseudofunctor.presheafHom (pobj x₁) (pobj x₂)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology (pobj x₁) (pobj x₂))
    let g₀ : Over.mk (π₁₀ ≫ ce x₁) ⟶ Over.mk (𝟙 T) :=
      Over.homMk (π₁₀ ≫ ce x₁) (Category.comp_id _)
    have hsh : Presieve.IsSheafFor
        (𝒴.X.toSchPseudofunctor.presheafHom (pobj x₁) (pobj x₂))
        (Presieve.ofArrows (fun _ : PUnit.{1} => Over.mk (π₁₀ ≫ ce x₁))
          (fun _ => g₀)) :=
      hP.isSheafFor_ofArrows_over _ (by exact hcov)
    have hcompat : ∀ (_j _j' : PUnit.{1}) (A' : Over T)
        (a : A' ⟶ Over.mk (π₁₀ ≫ ce x₁)) (b : A' ⟶ Over.mk (π₁₀ ≫ ce x₁)),
        a ≫ g₀ = b ≫ g₀ →
        (𝒴.X.toSchPseudofunctor.presheafHom (pobj x₁) (pobj x₂)).map a.op loc =
          (𝒴.X.toSchPseudofunctor.presheafHom (pobj x₁) (pobj x₂)).map b.op loc := by
      intro _j _j' A' a b _hab
      have ha : a.left ≫ (π₁₀ ≫ ce x₁) = A'.hom := a.w
      have hb : b.left ≫ (π₁₀ ≫ ce x₁) = A'.hom := b.w
      have hA := atlasDescentMap_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata φ
        a.left π₁₀ π₂₀ hW₀ ha ha
      have hB := atlasDescentMap_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata φ
        b.left π₁₀ π₂₀ hW₀ hb hb
      have hI := atlasDescentMap_indep A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata φ
        (a.left ≫ π₁₀) (b.left ≫ π₁₀) (a.left ≫ π₂₀) (b.left ≫ π₂₀)
        ((Category.assoc a.left π₁₀ (ce x₁)).trans
          ((congrArg (fun q => a.left ≫ q) hW₀).trans
            (Category.assoc a.left π₂₀ (ce x₂)).symm))
        ((Category.assoc b.left π₁₀ (ce x₁)).trans
          ((congrArg (fun q => b.left ≫ q) hW₀).trans
            (Category.assoc b.left π₂₀ (ce x₂)).symm))
        (by rw [Category.assoc, Category.assoc]; exact ha.trans hb.symm)
      refine hA.trans ?_
      refine (congrArg (fun m => (eqToHom (congrArg (fun q : A'.left ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
          (ha.symm.trans (Category.assoc a.left π₁₀ (ce x₁)).symm)) ≫ m ≫
        eqToHom (congrArg (fun q : A'.left ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          ((Category.assoc a.left π₁₀ (ce x₁)).trans ha)))) hI).trans ?_
      refine Eq.trans ?_ hB.symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    obtain ⟨t, ht, huniq⟩ := Stacks.AlgebraicGeometry.ExtendingFunctors.existsUnique_section_of_isSheafFor_ofArrows
      (fun _ : PUnit.{1} => Over.mk (π₁₀ ≫ ce x₁))
      (fun _ => g₀) hsh (fun _ => loc) hcompat
    have ht_pull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom t (π₁₀ ≫ ce x₁)
        (π₁₀ ≫ ce x₁) (π₁₀ ≫ ce x₁) (Category.comp_id _) (Category.comp_id _) = loc :=
      ht PUnit.unit
    have hconv : ∀ {W : Scheme.{u}} (g : W ⟶ T) (m : pobj x₁ ⟶ pobj x₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m) g g g
            (Category.comp_id g) (Category.comp_id g) =
          (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map m := by
      intro W g m
      have hcong : 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m =
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app (pobj x₁)).inv ≫ m ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app (pobj x₂)).hom :=
        Iso.homCongr_apply _ _ _
      simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
        Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      rw [hcong]
      simp [Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      have e1 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app (pobj x₁) ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x₁) = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      have e2 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app (pobj x₂) ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x₂) = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc, e1, congrArg (fun z => m ≫ z) e2]
      exact (Category.id_comp _).trans (Category.comp_id m)
    refine ⟨𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t, ?_⟩
    intro W π₁ π₂ hW
    have hv₁ : Limits.pullback.lift π₁ π₂ hW ≫ π₁₀ = π₁ := Limits.pullback.lift_fst π₁ π₂ hW
    have hv₂ : Limits.pullback.lift π₁ π₂ hW ≫ π₂₀ = π₂ := Limits.pullback.lift_snd π₁ π₂ hW
    have hvq : Limits.pullback.lift π₁ π₂ hW ≫ (π₁₀ ≫ ce x₁) = π₁ ≫ ce x₁ := by
      rw [← Category.assoc, hv₁]
    have h₁₁ : (Limits.pullback.lift π₁ π₂ hW ≫ π₁₀) ≫ ce x₁ = π₁ ≫ ce x₁ :=
      congrArg (· ≫ ce x₁) hv₁
    have hA := atlasDescentMap_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata φ
      (Limits.pullback.lift π₁ π₂ hW) π₁₀ π₂₀ hW₀ hvq hvq
    have hI := atlasDescentMap_indep A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata φ
      (Limits.pullback.lift π₁ π₂ hW ≫ π₁₀) π₁ (Limits.pullback.lift π₁ π₂ hW ≫ π₂₀) π₂
      ((Category.assoc (Limits.pullback.lift π₁ π₂ hW) π₁₀ (ce x₁)).trans
        ((congrArg (fun q => Limits.pullback.lift π₁ π₂ hW ≫ q) hW₀).trans
          (Category.assoc (Limits.pullback.lift π₁ π₂ hW) π₂₀ (ce x₂)).symm)) hW h₁₁
    calc (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t)
        = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t (π₁ ≫ ce x₁) (π₁ ≫ ce x₁)
            (π₁ ≫ ce x₁) (Category.comp_id _) (Category.comp_id _) := by
          rw [← hconv (π₁ ≫ ce x₁)
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t)]
          simp only [Equiv.apply_symm_apply]
      _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t
            (Limits.pullback.lift π₁ π₂ hW ≫ (π₁₀ ≫ ce x₁)) (π₁ ≫ ce x₁) (π₁ ≫ ce x₁)
            ((Category.comp_id _).trans hvq) ((Category.comp_id _).trans hvq) := by
          simp only [hvq]
      _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom loc
            (Limits.pullback.lift π₁ π₂ hW) (π₁ ≫ ce x₁) (π₁ ≫ ce x₁) hvq hvq := by
          rw [← ht_pull]
          simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
      _ = atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
            (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) := by
          refine hA.trans ?_
          refine (congrArg (fun m => (eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
              (hvq.symm.trans (Category.assoc (Limits.pullback.lift π₁ π₂ hW) π₁₀ (ce x₁)).symm)) ≫ m ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
              ((Category.assoc (Limits.pullback.lift π₁ π₂ hW) π₁₀ (ce x₁)).trans hvq)))) hI).trans ?_
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_self,
            Category.id_comp, Category.comp_id]
  refine ⟨fun {T} {x₁ x₂} φ => Classical.choose (hex φ), ?_⟩
  intro T x₁ x₂ φ W π₁ π₂ hW
  exact Classical.choose_spec (hex φ) π₁ π₂ hW

end HodgeAtoms.Stack.StacksBridge
