module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.CategoryTheory.Sites.Descent.StackOfComposite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Functor laws for the morphism assignment `pmap` of atlas descent: `pmap` preserves
identities and composition. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.pmap_laws"]
theorem exists_atlasDescentPmapLaws {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
            atlasBetaHom A ψ (ce x) (cα x).hom f₂)
    (pmap : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))},
      (x₁ ⟶ x₂) → (pobj x₁ ⟶ pobj x₂))
    (hpmap : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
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
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm)) :
    (∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      pmap (𝟙 x) = 𝟙 (pobj x)) ∧
    ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ x₃ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) (ψ : x₂ ⟶ x₃), pmap (φ ≫ ψ) = pmap φ ≫ pmap ψ := by
  have eqToHom_selfY : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y),
      eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have eqToHom_selfX : ∀ {W : Scheme.{u}}
      {Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y),
      eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have eqToIso_selfX : ∀ {W : Scheme.{u}}
      {Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y),
      eqToIso h = Iso.refl Y := by
    intro W Y h
    cases h
    rfl
  have hinj : ∀ {T W : Scheme.{u}} (q : W ⟶ T), Etale q → Surjective q →
      ∀ {a b : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {m n : a ⟶ b},
      (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map m =
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map n → m = n := by
    intro T W q hq1 hq2 a b m n hmn
    haveI : Etale q := hq1
    haveI : Surjective q := hq2
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => W) (fun _ => q) ∈
        Scheme.fppfTopology T := by
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage q)
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    apply Stacks.CategoryTheory.Pseudofunctor.DescentData.BindGlue.hom_ext_of_covering hcov
    intro Z t ht
    obtain ⟨i, p, hp⟩ := Sieve.ofArrows.exists ht
    have key : ∀ u : a ⟶ b,
        (𝒴.X.toSchPseudofunctor.mapComp' q.op.toLoc p.op.toLoc (p ≫ q).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app a ≫
          (𝒴.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map u) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' q.op.toLoc p.op.toLoc (p ≫ q).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app b =
        (𝒴.X.toSchPseudofunctor.map (p ≫ q).op.toLoc).toFunctor.map u :=
      fun u => 𝒴.X.toSchPseudofunctor.mapComp'_naturality_2 q.op.toLoc p.op.toLoc
        (p ≫ q).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) u
    rw [hp, ← key m, ← key n, hmn]
  have hβT : ∀ {T V' W : Scheme.{u}} (e : V' ⟶ T)
      {y : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
      (α : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj y ≅
        (ψ.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)) (f : W ⟶ V'),
      atlasBetaHom A ψ e α.hom f ≫
        (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α.inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
            rfl).inv.toNatTrans.app y) = 𝟙 _ := by
    intro T V' W e y s α f
    rw [atlasBetaHom_eq]
    simp [Category.assoc]
  have hTβ : ∀ {T V' W : Scheme.{u}} (e : V' ⟶ T)
      {y : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
      (α : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj y ≅
        (ψ.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)) (f : W ⟶ V'),
      (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α.inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
            rfl).inv.toNatTrans.app y) ≫
        atlasBetaHom A ψ e α.hom f = 𝟙 _ := by
    intro T V' W e y s α f
    rw [atlasBetaHom_eq]
    simp [Category.assoc]
  have hmap_eq' : ∀ {T W : Scheme.{u}} {q₁ q₂ : W ⟶ T} (h : q₁ = q₂)
      {a b : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} (m : a ⟶ b),
      (𝒴.X.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.map m =
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj a) h) ≫
        (𝒴.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.map m ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj b) h.symm) := by
    intro T W q₁ q₂ h a b m
    cases h
    simp [eqToHom_selfY]
  have hmapφ : ∀ {T W : Scheme.{u}} {q₁ q₂ : W ⟶ T} (h : q₁ = q₂)
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (f : x₁ ⟶ x₂),
      (𝒳.X.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.map f ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₂) h) =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₁) h) ≫
        (𝒳.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.map f := by
    intro T W q₁ q₂ h x₁ x₂ f
    cases h
    simp [eqToHom_selfX]
  have hmapφ_assoc : ∀ {T W : Scheme.{u}} {q₁ q₂ : W ⟶ T} (h : q₁ = q₂)
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (f : x₁ ⟶ x₂)
      {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj x₂ ⟶ Z),
      (𝒳.X.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.map f ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₂) h) ≫ g =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₁) h) ≫
        (𝒳.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.map f ≫ g := by
    intro T W q₁ q₂ h x₁ x₂ f Z g
    simp only [← Category.assoc, hmapφ h f]
  have hid : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      pmap (𝟙 x) = 𝟙 (pobj x) := by
    intro T x
    apply hinj (𝟙 (cov x) ≫ ce x) (by simpa using (hdata x).1)
      (by simpa using (hdata x).2.1)
    have hθid : (θ (atlasCompareIso A (cε x) (cε x) (𝟙 (cov x)) (𝟙 (cov x))
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
              (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x).symm ≪≫
          eqToIso (congrArg (fun q : cov x ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) rfl) ≪≫
          (𝒳.X.toSchPseudofunctor.map ((𝟙 (cov x) ≫ ce x)).op.toLoc).toFunctor.mapIso
            (asIso (𝟙 x)) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
              (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x)))).hom =
        𝟙 _ := by
      have hlift : atlasLiftIso A (ce x) (cε x) (𝟙 (cov x)) (𝟙 (cov x)) rfl =
          atlasCompareIso A (cε x) (cε x) (𝟙 (cov x)) (𝟙 (cov x))
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
                  (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : cov x ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) rfl) ≪≫
              (𝒳.X.toSchPseudofunctor.map ((𝟙 (cov x) ≫ ce x)).op.toLoc).toFunctor.mapIso
                (asIso (𝟙 x)) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
                  (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x)) := by
        rw [atlasLiftIso_eq]
        congr 1
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom]
        change ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (ce x).op.toLoc
            (𝟙 (cov x)).op.toLoc)).app x).inv ≫ 𝟙 _ ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (ce x).op.toLoc
            (𝟙 (cov x)).op.toLoc)).app x).hom =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
              (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x).inv ≫ 𝟙 _ ≫
            (𝒳.X.toSchPseudofunctor.map ((𝟙 (cov x) ≫ ce x)).op.toLoc).toFunctor.map (𝟙 x) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc
              (𝟙 (cov x)).op.toLoc ((𝟙 (cov x) ≫ ce x)).op.toLoc rfl)).app x).hom
        simp
      have hd := (hdata x).2.2.2 (𝟙 (cov x)) (𝟙 (cov x)) rfl
      rw [hlift] at hd
      simp only [eqToHom_selfY, Category.id_comp] at hd
      haveI : IsIso (atlasBetaHom A ψ (ce x) (cα x).hom (𝟙 (cov x))) := by
        rw [atlasBetaHom_eq]
        infer_instance
      apply (CategoryTheory.cancel_epi
        (atlasBetaHom A ψ (ce x) (cα x).hom (𝟙 (cov x)))).mp
      rw [hd, Category.comp_id]
    rw [hpmap (𝟙 x) (𝟙 (cov x)) (𝟙 (cov x)) rfl, hθid]
    simp only [eqToHom_selfY, Category.comp_id, Category.id_comp]
    rw [show (𝒴.X.toSchPseudofunctor.map ((𝟙 (cov x) ≫ ce x)).op.toLoc).toFunctor.map
        (𝟙 (pobj x)) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    exact hβT (ce x) (cα x) (𝟙 (cov x))
  have hcomp : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ x₃ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) (χ : x₂ ⟶ x₃), pmap (φ ≫ χ) = pmap φ ≫ pmap χ := by
    intro T x₁ x₂ x₃ φ χ
    have hex : ∃ (W : Scheme.{u}) (a : W ⟶ cov x₁) (b : W ⟶ cov x₂) (c : W ⟶ cov x₃),
        a ≫ ce x₁ = b ≫ ce x₂ ∧ b ≫ ce x₂ = c ≫ ce x₃ ∧
        Etale (a ≫ ce x₁) ∧ Surjective (a ≫ ce x₁) := by
      haveI : Etale (ce x₁) := (hdata x₁).1
      haveI : Etale (ce x₂) := (hdata x₂).1
      haveI : Etale (ce x₃) := (hdata x₃).1
      haveI : Surjective (ce x₁) := (hdata x₁).2.1
      haveI : Surjective (ce x₂) := (hdata x₂).2.1
      haveI : Surjective (ce x₃) := (hdata x₃).2.1
      refine ⟨Limits.pullback (Limits.pullback.fst (ce x₁) (ce x₂) ≫ ce x₁) (ce x₃),
        Limits.pullback.fst _ _ ≫ Limits.pullback.fst (ce x₁) (ce x₂),
        Limits.pullback.fst _ _ ≫ Limits.pullback.snd (ce x₁) (ce x₂),
        Limits.pullback.snd _ _, ?_, ?_, inferInstance, inferInstance⟩
      · rw [Category.assoc, Category.assoc, Limits.pullback.condition]
      · have h1 : (Limits.pullback.fst (Limits.pullback.fst (ce x₁) (ce x₂) ≫ ce x₁)
            (ce x₃) ≫ Limits.pullback.snd (ce x₁) (ce x₂)) ≫ ce x₂ =
            Limits.pullback.fst (Limits.pullback.fst (ce x₁) (ce x₂) ≫ ce x₁) (ce x₃) ≫
            (Limits.pullback.fst (ce x₁) (ce x₂) ≫ ce x₁) := by
          rw [Category.assoc, ← Limits.pullback.condition]
        rw [h1]
        exact Limits.pullback.condition
    obtain ⟨W, a, b, c, h12, h23, het, hsurj⟩ := hex
    have h13 : a ≫ ce x₁ = c ≫ ce x₃ := h12.trans h23
    have hκ :
        ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
              a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h12) ≪≫
            (𝒳.X.toSchPseudofunctor.map (b ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂)) ≪≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h23) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso χ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃))) =
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h13) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso (φ ≫ χ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)) := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
        CategoryTheory.Functor.mapIso_hom, asIso_hom, Category.assoc,
        Iso.hom_inv_id_assoc, Category.id_comp, hmapφ_assoc h23 φ,
        eqToHom_trans_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    have hcompIso :
        atlasCompareIso A (cε x₁) (cε x₂) a b
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h12) ≪≫
            (𝒳.X.toSchPseudofunctor.map (b ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂)) ≪≫
          atlasCompareIso A (cε x₂) (cε x₃) b c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h23) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso χ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)) =
          atlasCompareIso A (cε x₁) (cε x₃) a c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h13) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso (φ ≫ χ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)) := by
      rw [← hκ]
      simp only [atlasCompareIso_eq]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
        ← CategoryTheory.Functor.map_comp_assoc,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hθmid :
        (θ (atlasCompareIso A (cε x₁) (cε x₂) a b
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h12) ≪≫
            (𝒳.X.toSchPseudofunctor.map (b ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (θ (atlasCompareIso A (cε x₂) (cε x₃) b c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h23) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso χ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)))).hom =
          (θ (atlasCompareIso A (cε x₁) (cε x₃) a c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h13) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso (φ ≫ χ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)))).hom := by
      rw [← Iso.trans_hom, ← hθcoc, hcompIso]
    have hTβ_tail : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (t : (ψ.app (.mk (op W))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) ⟶ Z),
        ((Cat.Hom.toNatIso (ψ.naturality b.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc b.op.toLoc
            (b ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂) ≫
          atlasBetaHom A ψ (ce x₂) (cα x₂).hom b ≫ t = t := by
      intro Z t
      rw [atlasBetaHom_eq]
      simp [Category.assoc]
    have hθmid_tail : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (t : (ψ.app (.mk (op W))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₃ ⟶ A.U)) from ⟨⟨cs x₃⟩⟩)) ⟶ Z),
        (θ (atlasCompareIso A (cε x₁) (cε x₂) a b
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h12) ≪≫
            (𝒳.X.toSchPseudofunctor.map (b ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (θ (atlasCompareIso A (cε x₂) (cε x₃) b c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc
                b.op.toLoc (b ≫ ce x₂).op.toLoc rfl)).app x₂).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h23) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso χ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)))).hom ≫ t =
          (θ (atlasCompareIso A (cε x₁) (cε x₃) a c
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc
                a.op.toLoc (a ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h13) ≪≫
            (𝒳.X.toSchPseudofunctor.map (c ≫ ce x₃).op.toLoc).toFunctor.mapIso
              (asIso (φ ≫ χ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₃).op.toLoc
                c.op.toLoc (c ≫ ce x₃).op.toLoc rfl)).app x₃)))).hom ≫ t := by
      intro Z t
      rw [← Category.assoc, hθmid]
    apply hinj (a ≫ ce x₁) het hsurj
    rw [hpmap (φ ≫ χ) a c h13,
      CategoryTheory.Functor.map_comp _ (pmap φ) (pmap χ), hpmap φ a b h12,
      hmap_eq' h12 (pmap χ), hpmap χ b c h23]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_selfY,
      Category.id_comp, Category.comp_id, hTβ_tail, hθmid_tail]
  exact ⟨hid, hcomp⟩

end HodgeAtoms.Stack.StacksBridge
