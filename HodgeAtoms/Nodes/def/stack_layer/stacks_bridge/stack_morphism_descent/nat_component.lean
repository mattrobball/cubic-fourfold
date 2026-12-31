module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_component_indep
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


/-- Naturality components for atlas descent: for a scheme morphism `a : T' ⟶ T` and a point
`x` over `T`, a morphism from the descended object at the pullback of `x` to the pullback of
the descended object at `x`, whose pullbacks to any common refinement of the chosen covers
are the composite of the pulled-back descent identification, `θ` of the comparison
isomorphism, the inverse pulled-back identification, the transport isomorphism, and a
composition isomorphism. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component"]
theorem exists_atlasDescentNatComponent {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    :
    ∃ ζ : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶
          (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x),
      ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        {W : Scheme.{u}}
        (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₂ : W ⟶ cov x)
        (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
          π₂ ≫ ce x),
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            (ζ a x) =
                    atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x) :=
by
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have hex : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ m : pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶
          (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x),
      ∀ {W : Scheme.{u}}
        (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₂ : W ⟶ cov x)
        (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
          π₂ ≫ ce x),
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            m =
                              atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
    intro T' T a x
    classical
    let W₀ : Scheme.{u} := Limits.pullback
      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ a) (ce x)
    let π₁₀ : W₀ ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) :=
      Limits.pullback.fst
        (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ a) (ce x)
    let π₂₀ : W₀ ⟶ cov x := Limits.pullback.snd
      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ a) (ce x)
    have hW₀ : (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
        π₂₀ ≫ ce x := by
      rw [Category.assoc]
      exact Limits.pullback.condition
    haveI : Etale (ce x) := (hdata x).1
    haveI : Surjective (ce x) := (hdata x).2.1
    haveI : Etale (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
      (hdata _).1
    haveI : Surjective (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
      (hdata _).2.1
    let loc : (𝒴.X.toSchPseudofunctor.map
          (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ⟶
        (𝒴.X.toSchPseudofunctor.map
          (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) :=
                          atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁₀ ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁₀ π₂₀
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁₀.op.toLoc
                  (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂₀.op.toLoc (π₂₀ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂₀.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂₀.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂₀.op.toLoc
                (π₂₀ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x)
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => W₀)
        (fun _ => π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ∈
        Scheme.fppfTopology T' := by
      haveI : Etale π₁₀ := inferInstance
      haveI : Surjective π₁₀ := inferInstance
      haveI : Etale (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
        inferInstance
      haveI : Surjective (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
        inferInstance
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage
            (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    have hP : Presieve.IsSheaf (Scheme.fppfTopology.over T')
        (𝒴.X.toSchPseudofunctor.presheafHom
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology _ _)
    let g₀ : Over.mk (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ⟶
        Over.mk (𝟙 T') :=
      Over.homMk (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (Category.comp_id _)
    have hsh : Presieve.IsSheafFor
        (𝒴.X.toSchPseudofunctor.presheafHom
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        (Presieve.ofArrows (fun _ : PUnit.{1} =>
          Over.mk (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
          (fun _ => g₀)) :=
      hP.isSheafFor_ofArrows_over _ (by exact hcov)
    have hcompat : ∀ (_j _j' : PUnit.{1}) (A' : Over T')
        (a' b' : A' ⟶ Over.mk
          (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))),
        a' ≫ g₀ = b' ≫ g₀ →
        (𝒴.X.toSchPseudofunctor.presheafHom
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
            (pobj x))).map a'.op loc =
          (𝒴.X.toSchPseudofunctor.presheafHom
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
            (pobj x))).map b'.op loc := by
      intro _j _j' A' a' b' _hab
      have ha : a'.left ≫ (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) =
          A'.hom := a'.w
      have hb : b'.left ≫ (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) =
          A'.hom := b'.w
      have hA := atlasDescentNatComponent_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα
        hdata a x a'.left π₁₀ π₂₀ hW₀ ha ha
      have hB := atlasDescentNatComponent_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα
        hdata a x b'.left π₁₀ π₂₀ hW₀ hb hb
      have hI := atlasDescentNatComponent_indep A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata
        a x (a'.left ≫ π₁₀) (b'.left ≫ π₁₀) (a'.left ≫ π₂₀) (b'.left ≫ π₂₀)
        (by
          simp only [Category.assoc]
          rw [← Category.assoc π₁₀
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])
        (by
          simp only [Category.assoc]
          rw [← Category.assoc π₁₀
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])
        (by rw [Category.assoc, Category.assoc]; exact ha.trans hb.symm)
      refine hA.trans ?_
      refine (congrArg (fun m => (eqToHom (congrArg (fun q : A'.left ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
          (ha.symm.trans (Category.assoc a'.left π₁₀
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)) ≫ m ≫
        eqToHom (congrArg (fun q : A'.left ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
          ((Category.assoc a'.left π₁₀
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans ha)))) hI).trans ?_
      refine Eq.trans ?_ hB.symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    obtain ⟨t, ht, huniq⟩ :=
      Stacks.AlgebraicGeometry.ExtendingFunctors.existsUnique_section_of_isSheafFor_ofArrows
        (fun _ : PUnit.{1} =>
          Over.mk (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
        (fun _ => g₀) hsh (fun _ => loc) hcompat
    have ht_pull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom t
        (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (Category.comp_id _) (Category.comp_id _) = loc :=
      ht PUnit.unit
    have hconv : ∀ {W : Scheme.{u}} (g : W ⟶ T')
        (m : pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶
          (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m) g g g
            (Category.comp_id g) (Category.comp_id g) =
          (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map m := by
      intro W g m
      have hcong : 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m =
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T')))).symm.app
            (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv ≫ m ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T')))).symm.app
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))).hom :=
        Iso.homCongr_apply _ _ _
      simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
        Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      rw [hcong]
      simp [Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      have e1 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T'))).inv.toNatTrans.app
            (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T'))).hom.toNatTrans.app
            (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      have e2 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T'))).inv.toNatTrans.app
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T'))).hom.toNatTrans.app
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc, e1, congrArg (fun z => m ≫ z) e2]
      exact (Category.id_comp _).trans (Category.comp_id m)
    refine ⟨𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t, ?_⟩
    intro W π₁ π₂ hW
    have hvW : π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ a) =
        π₂ ≫ ce x :=
      (Category.assoc π₁ _ a).symm.trans hW
    have hv₁ : Limits.pullback.lift π₁ π₂ hvW ≫ π₁₀ = π₁ :=
      Limits.pullback.lift_fst π₁ π₂ hvW
    have hv₂ : Limits.pullback.lift π₁ π₂ hvW ≫ π₂₀ = π₂ :=
      Limits.pullback.lift_snd π₁ π₂ hvW
    have hvq : Limits.pullback.lift π₁ π₂ hvW ≫
        (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) =
        π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) := by
      rw [← Category.assoc, hv₁]
    have h₁₁ : (Limits.pullback.lift π₁ π₂ hvW ≫ π₁₀) ≫
        ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
        π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) :=
      congrArg (· ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hv₁
    have hA := atlasDescentNatComponent_pullback A ψ θ hθnat hθcoc pobj cov ce cs cε cα
      hdata a x (Limits.pullback.lift π₁ π₂ hvW) π₁₀ π₂₀ hW₀ hvq hvq
    have hI := atlasDescentNatComponent_indep A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata
      a x (Limits.pullback.lift π₁ π₂ hvW ≫ π₁₀) π₁
      (Limits.pullback.lift π₁ π₂ hvW ≫ π₂₀) π₂
      (by rw [hv₁, hv₂]; exact hW) hW h₁₁
    calc (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t)
        = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← hconv (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t)]
          simp only [Equiv.apply_symm_apply]
      _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t
            (Limits.pullback.lift π₁ π₂ hvW ≫
              (π₁₀ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            ((Category.comp_id _).trans hvq) ((Category.comp_id _).trans hvq) := by
          simp only [hvq]
      _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom loc
            (Limits.pullback.lift π₁ π₂ hvW)
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hvq hvq := by
          rw [← ht_pull]
          simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
      _ =                     atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
          refine hA.trans ?_
          refine (congrArg (fun m => (eqToHom (congrArg (fun q : W ⟶ T' =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                  (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
              (hvq.symm.trans (Category.assoc (Limits.pullback.lift π₁ π₂ hvW) π₁₀
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)) ≫ m ≫
            eqToHom (congrArg (fun q : W ⟶ T' =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                  ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
              ((Category.assoc (Limits.pullback.lift π₁ π₂ hvW) π₁₀
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans hvq)))) hI).trans ?_
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_self,
            Category.id_comp, Category.comp_id]
  refine ⟨fun {T'} {T} a x => Classical.choose (hex a x), ?_⟩
  intro T' T a x W π₁ π₂ hW
  exact Classical.choose_spec (hex a x) π₁ π₂ hW

end HodgeAtoms.Stack.StacksBridge
