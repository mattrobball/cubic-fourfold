module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_target_levels
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A representable morphism `f : X ⟶ S` pulled back along a smooth atlas `a : T ⟶ S` yields
an algebraic space `XT` with a bicategory equivalence from `TauCeti.Stack.twoFiberProduct f a.map` whose
projection `pXT` to `T` agrees with the second projection of the 2-fibre product. -/
private theorem relativeCechSource_twoFibreProductRep {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    ∃ (XT : AlgSpace.{u})
      (eXT : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)))
      (pXT : AlgSpace.toPresheaf.obj XT ⟶
        AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)),
      (∀ (W : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj ⟨op W⟩),
        pXT.app (op W) (pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj x)) =
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) x.snd) ∧
      (∀ (W : Scheme.{u}), (eXT.hom.app ⟨op W⟩).toFunctor.IsEquivalence) := by
  obtain ⟨R, _⟩ := hf.2.2 a.U a.map
  let _ : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
  let XT : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let ΦXT : TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT) :=
    { app := fun b => (R.equiv b.as).inv.toCatHom
      naturality := fun {b₁ b₂} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            (R.equiv b₂.as).inv.mapIso
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).map u).toFunctor.mapIso
                ((R.equiv b₁.as).asEquivalence.counitIso.symm.app x) ≪≫
              (R.naturality u.as).symm.app ((R.equiv b₁.as).inv.obj x)) ≪≫
            (R.equiv b₂.as).asEquivalence.unitIso.symm.app _)
          (fun _ => by
            rcases b₂ with ⟨⟨W⟩⟩
            exact Subsingleton.elim _ _))
      naturality_naturality := fun {b₁ b₂ u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
        rcases b₂ with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _
      naturality_id := fun b => by
        rcases b with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _
      naturality_comp := fun {b₁ b₂ b₃} _ _ => by
        rcases b₃ with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _ }
  have _ : ∀ b, (ΦXT.app b).toFunctor.IsEquivalence := fun b =>
    (R.equiv b.as).asEquivalence.isEquivalence_inverse
  let eXT : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)) :=
    ΦXT.equivalenceOfIsEquivalence
  refine ⟨XT, eXT, R.toBase, fun W x => ?_, fun W => ?_⟩
  · exact hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
      ((R.equiv (op W)).asEquivalence.counitIso.hom.app x).snd
  · exact (R.equiv (op W)).asEquivalence.isEquivalence_inverse

/-- The target relative Čech level is represented by an algebraic space `B` equipped with a
morphism `pB` to the atlas scheme `a.U` that agrees with the `0`-th coordinate projection. -/
private theorem relativeCechSource_targetProj {S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (B : AlgSpace.{u})
      (eB : Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)))
      (pB : AlgSpace.toPresheaf.obj B ⟶
        AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)),
      ∀ (W : Scheme.{u}) (x : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩).obj ⟨op W⟩),
        pB.app (op W) (pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj x)) =
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
            (x.snd (0 : Fin (n.unop.len + 1))) := by
  obtain ⟨B, ⟨eB⟩⟩ := relativeCechTargetLevels hS a n
  let pB : AlgSpace.toPresheaf.obj B ⟶
      AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U) :=
    { app := fun b => TypeCat.ofHom fun y =>
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
          (((eB.inv.app ⟨b⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj B).obj b)) from ⟨⟨y⟩⟩)).snd
            (0 : Fin (n.unop.len + 1)))
      naturality := fun {b₁ b₂} u => by
        ext y
        rcases b₁ with ⟨W₁⟩
        rcases b₂ with ⟨W₂⟩
        let yObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)).obj ⟨op W₁⟩ :=
          show ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj B).obj (op W₁))) from ⟨⟨y⟩⟩
        have hnat := ((eB.inv.naturality u.toLoc).hom.toNatTrans.app yObj).snd
        exact (hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
          (hnat (0 : Fin (n.unop.len + 1)))).trans
          (pt_map (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) u.unop _) }
  refine ⟨B, eB, pB, fun W x => ?_⟩
  have hunit := ((eB.unit.inv.as.app ⟨op W⟩).toNatTrans.app x).snd
  exact hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
    (hunit (0 : Fin (n.unop.len + 1)))

/-- Given representations `(XT, eXT, pXT)` of `X ×_S T` and `(B, eB, pB)` of the target Čech
level compatible over `T`, there is a strong transformation from the source relative Čech level
to the discrete pseudofunctor of `pullback pXT pB` whose projections recover `eXT` and `eB`. -/
private theorem relativeCechSource_pullbackTrans {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ)
    (XT : AlgSpace.{u})
    (eXT : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)))
    (pXT : AlgSpace.toPresheaf.obj XT ⟶
      AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
    (B : AlgSpace.{u})
    (eB : Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)))
    (pB : AlgSpace.toPresheaf.obj B ⟶
      AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
    (hpXT : ∀ (W : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj ⟨op W⟩),
      pXT.app (op W) (pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj x)) =
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) x.snd)
    (hpB : ∀ (W : Scheme.{u}) (x : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩).obj ⟨op W⟩),
      pB.app (op W) (pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj x)) =
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
          (x.snd (0 : Fin (n.unop.len + 1)))) :
    ∃ Φ : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩) ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (pullback pXT pB),
      (∀ (W : Scheme.{u}) (z : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          f a.map).obj ⟨n⟩).obj ⟨op W⟩),
        (pullback.fst pXT pB).app (op W) (pt _ ((Φ.app ⟨op W⟩).toFunctor.obj z)) =
          pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj
            { fst := z.fst
              snd := z.snd (0 : Fin (n.unop.len + 1))
              iso :=
                { hom := z.iso.hom (0 : Fin (n.unop.len + 1))
                  inv := z.iso.inv (0 : Fin (n.unop.len + 1))
                  hom_inv_id := congrFun z.iso.hom_inv_id (0 : Fin (n.unop.len + 1))
                  inv_hom_id := congrFun z.iso.inv_hom_id (0 : Fin (n.unop.len + 1)) } })) ∧
      (∀ (W : Scheme.{u}) (z : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          f a.map).obj ⟨n⟩).obj ⟨op W⟩),
        (pullback.snd pXT pB).app (op W) (pt _ ((Φ.app ⟨op W⟩).toFunctor.obj z)) =
          pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj
            { fst := (f.app ⟨op W⟩).toFunctor.obj z.fst
              snd := z.snd
              iso := z.iso })) := by
  let src := (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩
  let tgt := (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
    (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩
  let P := pullback pXT pB
  let mkP {W : Scheme.{u}} (x : (AlgSpace.toPresheaf.obj XT).obj (op W))
      (y : (AlgSpace.toPresheaf.obj B).obj (op W))
      (h : pXT.app (op W) x = pB.app (op W) y) : P.obj (op W) :=
    yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
      apply yonedaEquiv.injective
      change pXT.app (op W) (yonedaEquiv (yonedaEquiv.symm x)) =
        pB.app (op W) (yonedaEquiv (yonedaEquiv.symm y))
      simpa only [Equiv.apply_symm_apply] using h))
  have mkP_fst : ∀ {W : Scheme.{u}} {x : (AlgSpace.toPresheaf.obj XT).obj (op W)}
      {y : (AlgSpace.toPresheaf.obj B).obj (op W)}
      {h : pXT.app (op W) x = pB.app (op W) y},
      (pullback.fst pXT pB).app (op W) (mkP x y h) = x := by
    intro W x y h
    change yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) _ ≫
      pullback.fst pXT pB) = x
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have mkP_snd : ∀ {W : Scheme.{u}} {x : (AlgSpace.toPresheaf.obj XT).obj (op W)}
      {y : (AlgSpace.toPresheaf.obj B).obj (op W)}
      {h : pXT.app (op W) x = pB.app (op W) y},
      (pullback.snd pXT pB).app (op W) (mkP x y h) = y := by
    intro W x y h
    change yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) _ ≫
      pullback.snd pXT pB) = y
    rw [pullback.lift_snd, Equiv.apply_symm_apply]
  have P_ext : ∀ {W : Scheme.{u}} {z₁ z₂ : P.obj (op W)},
      (pullback.fst pXT pB).app (op W) z₁ = (pullback.fst pXT pB).app (op W) z₂ →
      (pullback.snd pXT pB).app (op W) z₁ = (pullback.snd pXT pB).app (op W) z₂ →
      z₁ = z₂ := by
    intro W z₁ z₂ h₁ h₂
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      change (pullback.fst pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₁)) =
        (pullback.fst pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₂))
      simpa only [Equiv.apply_symm_apply] using h₁
    · apply yonedaEquiv.injective
      change (pullback.snd pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₁)) =
        (pullback.snd pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₂))
      simpa only [Equiv.apply_symm_apply] using h₂
  let projXT (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      src.obj b ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj b :=
    { obj := fun z =>
        { fst := z.fst
          snd := z.snd (0 : Fin (n.unop.len + 1))
          iso :=
            { hom := z.iso.hom (0 : Fin (n.unop.len + 1))
              inv := z.iso.inv (0 : Fin (n.unop.len + 1))
              hom_inv_id := congrFun z.iso.hom_inv_id (0 : Fin (n.unop.len + 1))
              inv_hom_id := congrFun z.iso.inv_hom_id (0 : Fin (n.unop.len + 1)) } }
      map := fun φ =>
        { fst := φ.fst
          snd := φ.snd (0 : Fin (n.unop.len + 1))
          w := congrFun φ.w (0 : Fin (n.unop.len + 1)) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let projB (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      src.obj b ⥤ tgt.obj b :=
    { obj := fun z =>
        { fst := (f.app b).toFunctor.obj z.fst
          snd := z.snd
          iso := z.iso }
      map := fun φ =>
        { fst := (f.app b).toFunctor.map φ.fst
          snd := φ.snd
          w := φ.w }
      map_id := fun z => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (f.app b).toFunctor.map_id z.fst
        · rfl
      map_comp := fun φ ψ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (f.app b).toFunctor.map_comp φ.fst ψ.fst
        · rfl }
  let xXT (W : Scheme.{u}) (z : src.obj ⟨op W⟩) : (AlgSpace.toPresheaf.obj XT).obj (op W) :=
    pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj ((projXT ⟨op W⟩).obj z))
  let xB (W : Scheme.{u}) (z : src.obj ⟨op W⟩) : (AlgSpace.toPresheaf.obj B).obj (op W) :=
    pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj ((projB ⟨op W⟩).obj z))
  have hcompat : ∀ (W : Scheme.{u}) (z : src.obj ⟨op W⟩),
      pXT.app (op W) (xXT W z) = pB.app (op W) (xB W z) := fun W z =>
    (hpXT W ((projXT ⟨op W⟩).obj z)).trans (hpB W ((projB ⟨op W⟩).obj z)).symm
  let Φobj (W : Scheme.{u}) (z : src.obj ⟨op W⟩) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op W⟩ :=
    show ULift.{u + 1} (Discrete (P.obj (op W))) from ⟨⟨mkP (xXT W z) (xB W z) (hcompat W z)⟩⟩
  have hpt_Φobj : ∀ (W : Scheme.{u}) (z : src.obj ⟨op W⟩),
      pt P (Φobj W z) = mkP (xXT W z) (xB W z) (hcompat W z) := fun _ _ => rfl
  have hmap_iso : ∀ {F' G' H' : SchPseudofunctor.{u}} (L : F' ⟶ G') (R : H' ⟶ G')
      {b₁ b₂ : Scheme.{u}ᵒᵖ} (k : b₁ ⟶ b₂)
      (x : CategoricalPullback (L.app ⟨b₁⟩).toFunctor (R.app ⟨b₁⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L R k).obj x).iso.hom =
        (L.naturality k.toLoc).hom.toNatTrans.app x.fst ≫
          (G'.map k.toLoc).toFunctor.map x.iso.hom ≫
          (R.naturality k.toLoc).inv.toNatTrans.app x.snd := by
    intro F' G' H' L R b₁ b₂ k x
    rfl
  have hpt : ∀ (W₁ W₂ : Scheme.{u})
      (u : (LocallyDiscrete.mk (op W₁) : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶
        LocallyDiscrete.mk (op W₂))
      (z : src.obj ⟨op W₁⟩),
      pt P (Φobj W₂ ((src.map u).toFunctor.obj z)) =
        pt P (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u).toFunctor.obj (Φobj W₁ z)) := by
    intro W₁ W₂ u z
    have hu_eq : u = u.as.unop.op.toLoc := rfl
    have hnat_f : ∀ i : Fin (n.unop.len + 1),
        ((f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor).naturality u).hom.toNatTrans.app z.fst i =
          (f.naturality u).hom.toNatTrans.app z.fst := by
      intro i
      change 𝟙 _ ≫ (f.naturality u).hom.toNatTrans.app z.fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hnat_id : ∀ i : Fin (n.unop.len + 1),
        ((𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor).naturality u).hom.toNatTrans.app
          ((f.app ⟨op W₁⟩).toFunctor.obj z.fst) i = 𝟙 _ := by
      intro i
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp only [Category.comp_id]
      rfl
    apply P_ext
    · rw [hpt_Φobj, mkP_fst (h := hcompat W₂ _), hu_eq, pt_map P u.as.unop (Φobj W₁ z), hpt_Φobj]
      have hnatFst : (pullback.fst pXT pB).app (op W₂)
          (P.map u.as (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z))) =
          (AlgSpace.toPresheaf.obj XT).map u.as (xXT W₁ z) := by
        have h := congrArg
          (fun k : P.obj (op W₁) ⟶ (AlgSpace.toPresheaf.obj XT).obj (op W₂) =>
            k (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z)))
          ((pullback.fst pXT pB).naturality u.as)
        simpa only [types_comp_apply, mkP_fst] using h
      change xXT W₂ ((src.map u.as.unop.op.toLoc).toFunctor.obj z) =
        (pullback.fst pXT pB).app (op W₂)
          (P.map u.as (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z)))
      rw [hnatFst]
      have hprojXT : (projXT ⟨op W₂⟩).obj ((src.map u).toFunctor.obj z) ≅
          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).map u).toFunctor.obj ((projXT ⟨op W₁⟩).obj z) :=
        Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app ⟨op W₂⟩).toFunctor.map (𝟙 _) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f a.map u.as).obj ((projXT ⟨op W₁⟩).obj z)).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as).obj z).iso.hom
              (0 : Fin (n.unop.len + 1)) ≫ (a.map.app ⟨op W₂⟩).toFunctor.map (𝟙 _)
          erw [(f.app ⟨op W₂⟩).toFunctor.map_id, (a.map.app ⟨op W₂⟩).toFunctor.map_id,
            Category.id_comp, Category.comp_id]
          rw [hmap_iso f a.map u.as ((projXT ⟨op W₁⟩).obj z)]
          have hR := congrFun (hmap_iso
            (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as z)
            (0 : Fin (n.unop.len + 1))
          rw [hR]
          change (f.naturality u).hom.toNatTrans.app z.fst ≫ _ =
            ((f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor).naturality u).hom.toNatTrans.app z.fst
              (0 : Fin (n.unop.len + 1)) ≫ _
          rw [hnat_f (0 : Fin (n.unop.len + 1))]
          rfl)
      exact (hom_eq _ ((eXT.hom.app ⟨op W₂⟩).toFunctor.map hprojXT.hom)).trans
        ((hom_eq _ ((eXT.hom.naturality u).hom.toNatTrans.app ((projXT ⟨op W₁⟩).obj z))).trans
          (pt_map _ u.as.unop _))
    · rw [hpt_Φobj, mkP_snd (h := hcompat W₂ _), hu_eq, pt_map P u.as.unop (Φobj W₁ z), hpt_Φobj]
      have hnatSnd : (pullback.snd pXT pB).app (op W₂)
          (P.map u.as (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z))) =
          (AlgSpace.toPresheaf.obj B).map u.as (xB W₁ z) := by
        have h := congrArg
          (fun k : P.obj (op W₁) ⟶ (AlgSpace.toPresheaf.obj B).obj (op W₂) =>
            k (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z)))
          ((pullback.snd pXT pB).naturality u.as)
        simpa only [types_comp_apply, mkP_snd] using h
      change xB W₂ ((src.map u.as.unop.op.toLoc).toFunctor.obj z) =
        (pullback.snd pXT pB).app (op W₂)
          (P.map u.as (mkP (xXT W₁ z) (xB W₁ z) (hcompat W₁ z)))
      rw [hnatSnd]
      have hprojB : (projB ⟨op W₂⟩).obj ((src.map u).toFunctor.obj z) ≅
          (tgt.map u).toFunctor.obj ((projB ⟨op W₁⟩).obj z) :=
        Limits.CategoricalPullback.mkIso
          { hom := (f.naturality u).hom.toNatTrans.app z.fst
            inv := (f.naturality u).inv.toNatTrans.app z.fst
            hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app (f.naturality u) z.fst
            inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app (f.naturality u) z.fst }
          (Iso.refl _)
          (by
            funext i
            change (f.naturality u).hom.toNatTrans.app z.fst ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                  (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
                  (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as).obj ((projB ⟨op W₁⟩).obj z)).iso.hom i =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as).obj z).iso.hom i ≫
                (a.map.app ⟨op W₂⟩).toFunctor.map (𝟙 _)
            erw [(a.map.app ⟨op W₂⟩).toFunctor.map_id, Category.comp_id]
            have hL := congrFun (hmap_iso
              (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as ((projB ⟨op W₁⟩).obj z)) i
            have hR := congrFun (hmap_iso
              (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) u.as z) i
            rw [hL, hR]
            change (f.naturality u).hom.toNatTrans.app z.fst ≫
                (((𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor).naturality u).hom.toNatTrans.app
                  ((f.app ⟨op W₁⟩).toFunctor.obj z.fst) i ≫ _) =
              ((f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor).naturality u).hom.toNatTrans.app z.fst i ≫ _
            rw [hnat_id i, hnat_f i]
            erw [Category.id_comp]
            rfl)
      exact (hom_eq _ ((eB.hom.app ⟨op W₂⟩).toFunctor.map hprojB.hom)).trans
        ((hom_eq _ ((eB.hom.naturality u).hom.toNatTrans.app ((projB ⟨op W₁⟩).obj z))).trans
          (pt_map _ u.as.unop _))
  refine ⟨
    { app := fun b =>
        match b with
        | ⟨⟨W⟩⟩ =>
          Functor.toCatHom (C := src.obj ⟨op W⟩) (D := (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op W⟩)
            { obj := Φobj W
              map := fun {z₁ z₂} φ =>
                homOfEq P (P_ext
                  (by
                    simp only [hpt_Φobj, mkP_fst]
                    exact hom_eq _ ((eXT.hom.app ⟨op W⟩).toFunctor.map ((projXT ⟨op W⟩).map φ)))
                  (by
                    simp only [hpt_Φobj, mkP_snd]
                    exact hom_eq _ ((eB.hom.app ⟨op W⟩).toFunctor.map ((projB ⟨op W⟩).map φ))))
              map_id := fun _ => Subsingleton.elim _ _
              map_comp := fun _ _ => Subsingleton.elim _ _ }
      naturality := fun {b₁ b₂} u => by
        rcases b₁ with ⟨⟨W₁⟩⟩
        rcases b₂ with ⟨⟨W₂⟩⟩
        exact Cat.Hom.isoMk (NatIso.ofComponents
          (fun z =>
            { hom := homOfEq P (hpt W₁ W₂ u z)
              inv := homOfEq P (hpt W₁ W₂ u z).symm
              hom_inv_id := Subsingleton.elim _ _
              inv_hom_id := Subsingleton.elim _ _ })
          (fun _ => Subsingleton.elim _ _))
      naturality_naturality := fun {b₁ b₂ u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
        rcases b₂ with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _
      naturality_id := fun b => by
        rcases b with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _
      naturality_comp := fun {b₁ b₂ b₃} _ _ => by
        rcases b₃ with ⟨⟨W⟩⟩
        ext x
        exact Subsingleton.elim _ _ },
    fun W z => mkP_fst (h := hcompat W z), fun W z => mkP_snd (h := hcompat W z)⟩

/-- A strong transformation from the source relative Čech level to `CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (pullback pXT pB)`
whose projections recover the equivalences `eXT` and `eB` is a bicategory equivalence. -/
private theorem relativeCechSource_pullbackEquiv {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ)
    (XT : AlgSpace.{u})
    (eXT : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)))
    (pXT : AlgSpace.toPresheaf.obj XT ⟶
      AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
    (hXT_eq : ∀ (W : Scheme.{u}), (eXT.hom.app ⟨op W⟩).toFunctor.IsEquivalence)
    (B : AlgSpace.{u})
    (eB : Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)))
    (pB : AlgSpace.toPresheaf.obj B ⟶
      AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
    (hpXT : ∀ (W : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj ⟨op W⟩),
      pXT.app (op W) (pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj x)) =
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) x.snd)
    (hpB : ∀ (W : Scheme.{u}) (x : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩).obj ⟨op W⟩),
      pB.app (op W) (pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj x)) =
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
          (x.snd (0 : Fin (n.unop.len + 1)))) :
    Nonempty (Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (pullback pXT pB))) := by
  let src := (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩
  let tgt := (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
    (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩
  let T := AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)
  let P := pullback pXT pB
  obtain ⟨Φ, hΦ_fst, hΦ_snd⟩ :=
    relativeCechSource_pullbackTrans f a n XT eXT pXT B eB pB hpXT hpB
  have P_ext : ∀ {W : Scheme.{u}} {z₁ z₂ : P.obj (op W)},
      (pullback.fst pXT pB).app (op W) z₁ = (pullback.fst pXT pB).app (op W) z₂ →
      (pullback.snd pXT pB).app (op W) z₁ = (pullback.snd pXT pB).app (op W) z₂ →
      z₁ = z₂ := by
    intro W z₁ z₂ h₁ h₂
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      change (pullback.fst pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₁)) =
        (pullback.fst pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₂))
      simpa only [Equiv.apply_symm_apply] using h₁
    · apply yonedaEquiv.injective
      change (pullback.snd pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₁)) =
        (pullback.snd pXT pB).app (op W) (yonedaEquiv (yonedaEquiv.symm z₂))
      simpa only [Equiv.apply_symm_apply] using h₂
  let projXT (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      src.obj b ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj b :=
    { obj := fun z =>
        { fst := z.fst
          snd := z.snd (0 : Fin (n.unop.len + 1))
          iso :=
            { hom := z.iso.hom (0 : Fin (n.unop.len + 1))
              inv := z.iso.inv (0 : Fin (n.unop.len + 1))
              hom_inv_id := congrFun z.iso.hom_inv_id (0 : Fin (n.unop.len + 1))
              inv_hom_id := congrFun z.iso.inv_hom_id (0 : Fin (n.unop.len + 1)) } }
      map := fun φ =>
        { fst := φ.fst
          snd := φ.snd (0 : Fin (n.unop.len + 1))
          w := congrFun φ.w (0 : Fin (n.unop.len + 1)) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let projB (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      src.obj b ⥤ tgt.obj b :=
    { obj := fun z =>
        { fst := (f.app b).toFunctor.obj z.fst
          snd := z.snd
          iso := z.iso }
      map := fun φ =>
        { fst := (f.app b).toFunctor.map φ.fst
          snd := φ.snd
          w := φ.w }
      map_id := fun z => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (f.app b).toFunctor.map_id z.fst
        · rfl
      map_comp := fun φ ψ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (f.app b).toFunctor.map_comp φ.fst ψ.fst
        · rfl }
  have hT_sub : ∀ {W : Scheme.{u}} {m₁ m₂ : (schemeStack a.U).toSchPseudofunctor.obj ⟨op W⟩},
      Subsingleton (m₁ ⟶ m₂) := fun {W m₁ m₂} =>
    inferInstanceAs (Subsingleton
      ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} T).obj ⟨op W⟩ from m₁) ⟶
        (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} T).obj ⟨op W⟩ from m₂)))
  have hΦ_equiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (Φ.app b).toFunctor.IsEquivalence := by
    rintro ⟨⟨W⟩⟩
    let Fb := (Φ.app ⟨op W⟩).toFunctor
    have _ : (eXT.hom.app ⟨op W⟩).toFunctor.IsEquivalence := hXT_eq W
    let eB_app : CategoryTheory.Equivalence (tgt.obj ⟨op W⟩)
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)).obj ⟨op W⟩) :=
      { functor := (eB.hom.app ⟨op W⟩).toFunctor
        inverse := (eB.inv.app ⟨op W⟩).toFunctor
        unitIso := NatIso.ofComponents
          (fun x =>
            { hom := (eB.unit.hom.as.app ⟨op W⟩).toNatTrans.app x
              inv := (eB.unit.inv.as.app ⟨op W⟩).toNatTrans.app x
              hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app ⟨op W⟩).toNatTrans.app x)
                eB.unit.hom_inv_id
              inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app ⟨op W⟩).toNatTrans.app x)
                eB.unit.inv_hom_id })
          (fun u => (eB.unit.hom.as.app ⟨op W⟩).toNatTrans.naturality u)
        counitIso := NatIso.ofComponents
          (fun x =>
            { hom := (eB.counit.hom.as.app ⟨op W⟩).toNatTrans.app x
              inv := (eB.counit.inv.as.app ⟨op W⟩).toNatTrans.app x
              hom_inv_id := Subsingleton.elim _ _
              inv_hom_id := Subsingleton.elim _ _ })
          (fun _ => Subsingleton.elim _ _)
        functor_unitIso_comp := fun _ => Subsingleton.elim _ _ }
    have _ : (eB.hom.app ⟨op W⟩).toFunctor.IsEquivalence := eB_app.isEquivalence_functor
    have hFaith : Fb.Faithful :=
      { map_injective := fun {z₁ z₂} {φ₁ φ₂} _ => by
          apply Limits.CategoricalPullback.hom_ext
          · have hp : (projXT ⟨op W⟩).map φ₁ = (projXT ⟨op W⟩).map φ₂ :=
              (eXT.hom.app ⟨op W⟩).toFunctor.map_injective (Subsingleton.elim _ _)
            exact congrArg (fun q => q.fst) hp
          · funext i
            exact @Subsingleton.elim _ hT_sub _ _ }
    have hFull : Fb.Full :=
      { map_surjective := fun {z₁ z₂} ψ => by
          have hpt : pt P (Fb.obj z₁) = pt P (Fb.obj z₂) := hom_eq P ψ
          have hxXT : pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj ((projXT ⟨op W⟩).obj z₁)) =
              pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj ((projXT ⟨op W⟩).obj z₂)) := by
            have h1 := congrArg ((pullback.fst pXT pB).app (op W)) hpt
            rw [show Fb.obj z₁ = (Φ.app ⟨op W⟩).toFunctor.obj z₁ from rfl,
              show Fb.obj z₂ = (Φ.app ⟨op W⟩).toFunctor.obj z₂ from rfl,
              hΦ_fst W z₁, hΦ_fst W z₂] at h1
            exact h1
          have hxB : pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj ((projB ⟨op W⟩).obj z₁)) =
              pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj ((projB ⟨op W⟩).obj z₂)) := by
            have h2 := congrArg ((pullback.snd pXT pB).app (op W)) hpt
            rw [show Fb.obj z₁ = (Φ.app ⟨op W⟩).toFunctor.obj z₁ from rfl,
              show Fb.obj z₂ = (Φ.app ⟨op W⟩).toFunctor.obj z₂ from rfl,
              hΦ_snd W z₁, hΦ_snd W z₂] at h2
            exact h2
          let α : (projXT ⟨op W⟩).obj z₁ ⟶ (projXT ⟨op W⟩).obj z₂ :=
            (eXT.hom.app ⟨op W⟩).toFunctor.preimage (homOfEq _ hxXT)
          let β : (projB ⟨op W⟩).obj z₁ ⟶ (projB ⟨op W⟩).obj z₂ :=
            (eB.hom.app ⟨op W⟩).toFunctor.preimage (homOfEq _ hxB)
          have hfst : (f.app ⟨op W⟩).toFunctor.map α.fst = β.fst := by
            have hwα : (f.app ⟨op W⟩).toFunctor.map α.fst ≫ z₂.iso.hom (0 : Fin (n.unop.len + 1)) =
                z₁.iso.hom (0 : Fin (n.unop.len + 1)) ≫ (a.map.app ⟨op W⟩).toFunctor.map α.snd :=
              α.w
            have hwβ : β.fst ≫ z₂.iso.hom (0 : Fin (n.unop.len + 1)) =
                z₁.iso.hom (0 : Fin (n.unop.len + 1)) ≫
                  (a.map.app ⟨op W⟩).toFunctor.map (β.snd (0 : Fin (n.unop.len + 1))) :=
              congrFun β.w (0 : Fin (n.unop.len + 1))
            have hsnd0 : α.snd = β.snd (0 : Fin (n.unop.len + 1)) := @Subsingleton.elim _ hT_sub _ _
            have hmul : (f.app ⟨op W⟩).toFunctor.map α.fst ≫ z₂.iso.hom (0 : Fin (n.unop.len + 1)) =
                β.fst ≫ z₂.iso.hom (0 : Fin (n.unop.len + 1)) := by
              rw [hwα, hsnd0, ← hwβ]
            let iso0 : (f.app ⟨op W⟩).toFunctor.obj z₂.fst ≅
                (a.map.app ⟨op W⟩).toFunctor.obj (z₂.snd (0 : Fin (n.unop.len + 1))) :=
              { hom := z₂.iso.hom (0 : Fin (n.unop.len + 1))
                inv := z₂.iso.inv (0 : Fin (n.unop.len + 1))
                hom_inv_id := congrFun z₂.iso.hom_inv_id (0 : Fin (n.unop.len + 1))
                inv_hom_id := congrFun z₂.iso.inv_hom_id (0 : Fin (n.unop.len + 1)) }
            exact (cancel_mono iso0.hom).1 hmul
          let φ : z₁ ⟶ z₂ :=
            { fst := α.fst
              snd := β.snd
              w := funext fun i => by
                change (f.app ⟨op W⟩).toFunctor.map α.fst ≫ z₂.iso.hom i =
                  z₁.iso.hom i ≫ (a.map.app ⟨op W⟩).toFunctor.map (β.snd i)
                rw [hfst]
                exact congrFun β.w i }
          exact ⟨φ, Subsingleton.elim _ _⟩ }
    have hEss : Fb.EssSurj :=
      { mem_essImage := fun y => by
          let yXT : (AlgSpace.toPresheaf.obj XT).obj (op W) :=
            (pullback.fst pXT pB).app (op W) (pt P y)
          let yB : (AlgSpace.toPresheaf.obj B).obj (op W) :=
            (pullback.snd pXT pB).app (op W) (pt P y)
          have hyCond : pXT.app (op W) yXT = pB.app (op W) yB := by
            have hc := congrFun (congrArg (fun k => (k : _ → _))
              (congrArg (fun η => η.app (op W)) (pullback.condition (f := pXT) (g := pB)))) (pt P y)
            exact hc
          let yXTObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)).obj ⟨op W⟩ :=
            show ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj XT).obj (op W))) from ⟨⟨yXT⟩⟩
          let yBObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)).obj ⟨op W⟩ :=
            show ULift.{u + 1} (Discrete ((AlgSpace.toPresheaf.obj B).obj (op W))) from ⟨⟨yB⟩⟩
          let u := (eXT.hom.app ⟨op W⟩).toFunctor.objPreimage yXTObj
          have hu : pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj u) = yXT :=
            hom_eq _ ((eXT.hom.app ⟨op W⟩).toFunctor.objObjPreimageIso yXTObj).hom
          let v := (eB.hom.app ⟨op W⟩).toFunctor.objPreimage yBObj
          have hv : pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj v) = yB :=
            hom_eq _ ((eB.hom.app ⟨op W⟩).toFunctor.objObjPreimageIso yBObj).hom
          have hT : pt T u.snd = pt T (v.snd (0 : Fin (n.unop.len + 1))) := by
            rw [← hpXT W u, hu, hyCond, ← hv, hpB W v]
          let δ : u.snd ≅ v.snd (0 : Fin (n.unop.len + 1)) :=
            { hom := homOfEq T hT
              inv := homOfEq T hT.symm
              hom_inv_id := @Subsingleton.elim _ hT_sub _ _
              inv_hom_id := @Subsingleton.elim _ hT_sub _ _ }
          let v0Iso : v.fst ≅ (a.map.app ⟨op W⟩).toFunctor.obj (v.snd (0 : Fin (n.unop.len + 1))) :=
            { hom := v.iso.hom (0 : Fin (n.unop.len + 1))
              inv := v.iso.inv (0 : Fin (n.unop.len + 1))
              hom_inv_id := congrFun v.iso.hom_inv_id (0 : Fin (n.unop.len + 1))
              inv_hom_id := congrFun v.iso.inv_hom_id (0 : Fin (n.unop.len + 1)) }
          let γ : (f.app ⟨op W⟩).toFunctor.obj u.fst ≅ v.fst :=
            u.iso ≪≫ (a.map.app ⟨op W⟩).toFunctor.mapIso δ ≪≫ v0Iso.symm
          let z : src.obj ⟨op W⟩ :=
            { fst := u.fst
              snd := v.snd
              iso :=
                { hom := fun i => γ.hom ≫ v.iso.hom i
                  inv := fun i => v.iso.inv i ≫ γ.inv
                  hom_inv_id := funext fun i => by
                    have hi : v.iso.hom i ≫ v.iso.inv i = 𝟙 _ := congrFun v.iso.hom_inv_id i
                    change (γ.hom ≫ v.iso.hom i) ≫ (v.iso.inv i ≫ γ.inv) = 𝟙 _
                    erw [Category.assoc, ← Category.assoc (v.iso.hom i), hi, Category.id_comp,
                      γ.hom_inv_id]
                  inv_hom_id := funext fun i => by
                    have hi : v.iso.inv i ≫ v.iso.hom i = 𝟙 _ := congrFun v.iso.inv_hom_id i
                    change (v.iso.inv i ≫ γ.inv) ≫ (γ.hom ≫ v.iso.hom i) = 𝟙 _
                    erw [Category.assoc, ← Category.assoc γ.inv, γ.inv_hom_id, Category.id_comp, hi] } }
          have hzXT : (projXT ⟨op W⟩).obj z ≅ u :=
            Limits.CategoricalPullback.mkIso (Iso.refl _) δ.symm (by
              have hv0 : v.iso.inv (0 : Fin (n.unop.len + 1)) ≫
                  v.iso.hom (0 : Fin (n.unop.len + 1)) = 𝟙 _ :=
                congrFun v.iso.inv_hom_id (0 : Fin (n.unop.len + 1))
              dsimp only [projXT, z, γ, v0Iso, Iso.refl_hom, Iso.symm_hom, Iso.trans_hom,
                Functor.mapIso_hom]
              erw [(f.app ⟨op W⟩).toFunctor.map_id, Category.id_comp]
              erw [Category.assoc, Category.assoc, Category.assoc,
                ← Category.assoc (v.iso.inv (0 : Fin (n.unop.len + 1))),
                hv0, Category.id_comp,
                ← (a.map.app ⟨op W⟩).toFunctor.map_comp, δ.hom_inv_id,
                (a.map.app ⟨op W⟩).toFunctor.map_id, Category.comp_id])
          have hzB : (projB ⟨op W⟩).obj z ≅ v :=
            Limits.CategoricalPullback.mkIso γ (Iso.refl _) (by
              funext i
              change γ.hom ≫ v.iso.hom i =
                (γ.hom ≫ v.iso.hom i) ≫ (a.map.app ⟨op W⟩).toFunctor.map (𝟙 (v.snd i))
              erw [(a.map.app ⟨op W⟩).toFunctor.map_id, Category.comp_id])
          have hz_pt : pt P (Fb.obj z) = pt P y := by
            apply P_ext
            · rw [show Fb.obj z = (Φ.app ⟨op W⟩).toFunctor.obj z from rfl, hΦ_fst]
              exact (hom_eq _ ((eXT.hom.app ⟨op W⟩).toFunctor.map hzXT.hom)).trans hu
            · rw [show Fb.obj z = (Φ.app ⟨op W⟩).toFunctor.obj z from rfl, hΦ_snd]
              exact (hom_eq _ ((eB.hom.app ⟨op W⟩).toFunctor.map hzB.hom)).trans hv
          exact ⟨z, ⟨{ hom := homOfEq P hz_pt
                       inv := homOfEq P hz_pt.symm
                       hom_inv_id := Subsingleton.elim _ _
                       inv_hom_id := Subsingleton.elim _ _ }⟩⟩ }
    exact ⟨hFaith, hFull, hEss⟩
  exact ⟨Φ.equivalenceOfIsEquivalence⟩

/-- The source Čech level is the pullback over `T` of `X ×_S T` and the target level:
`XT` represents the 2-fibre product `X ×_S T` with `pXT` its projection to `T`, `B`
represents the target Čech level with `pB` its first atlas projection to `T`, and the
source level is equivalent to the discrete pseudofunctor of `pullback pXT pB`. -/
@[blueprint "relative_cech_source_levels"]
theorem relativeCechSourceLevels {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (XT : AlgSpace.{u})
      (eXT : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj XT)))
      (pXT : AlgSpace.toPresheaf.obj XT ⟶
        AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U))
      (B : AlgSpace.{u})
      (eB : Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)))
      (pB : AlgSpace.toPresheaf.obj B ⟶
        AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)),
      (∀ (W : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f a.map).obj ⟨op W⟩),
        pXT.app (op W) (pt _ ((eXT.hom.app ⟨op W⟩).toFunctor.obj x)) =
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) x.snd) ∧
      (∀ (W : Scheme.{u}) (x : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩).obj ⟨op W⟩),
        pB.app (op W) (pt _ ((eB.hom.app ⟨op W⟩).toFunctor.obj x)) =
          pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj a.U)) (x.snd (0 : Fin (n.unop.len + 1)))) ∧
      Nonempty (Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (pullback pXT pB))) := by
  obtain ⟨XT, eXT, pXT, hpXT, hXT_eq⟩ := relativeCechSource_twoFibreProductRep f hf a
  obtain ⟨B, eB, pB, hpB⟩ := relativeCechSource_targetProj hS a n
  exact ⟨XT, eXT, pXT, B, eB, pB, hpXT, hpB,
    relativeCechSource_pullbackEquiv f a n XT eXT pXT hXT_eq B eB pB hpXT hpB⟩

end HodgeAtoms.Stack
