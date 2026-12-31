module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Two maps `a, b : h_U ⟶ 𝒳` over `U` determine a scheme-valued point of the self-fibre
product of the bridge stack over the point stack of `S`, whose two components are isomorphic
to the objects determined by `a` and `b` at the identity of `U`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.exists_point_of_pair"]
theorem exists_point_of_pair_twoFibreProduct (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (ha : 𝒳.str ((a.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
    (hb : 𝒳.str ((b.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom) :
    ∃ (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom).val.obj)
      (hy : y ⋙ (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom).val.p = Over.map U.hom),
      (∃ e : (Stacks.CategoryTheory.Functor.sliceValue
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val.val.p U (Y₁' y) (h1' hy)).val ≅
        (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
          ToBigFppfObj B S hS 𝒳)),
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom) ∧
      (∃ e : (Stacks.CategoryTheory.Functor.sliceValue
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val.val.p U (Y₂' y) (h2' hy)).val ≅
        (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (b.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hb⟩ :
          ToBigFppfObj B S hS 𝒳)),
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom) := by
  have hτa : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((a.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom := by
    intro T h
    let x : (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩
    let x₀ : (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op U.left.obj)) :=
      show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩
    have e : x ⟶ ((schemeStack U.left.obj).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
      homOfEq (yoneda.obj U.left.obj) (Category.comp_id h).symm
    refine (str_eq_of_hom 𝒳 ((a.app (.mk (op T))).toFunctor.map e)).trans ?_
    refine (str_eq_of_hom 𝒳 ((Cat.Hom.toNatIso (a.naturality h.op.toLoc)).hom.app _)).trans ?_
    exact (str_pullback 𝒳 h _).trans (congrArg (h ≫ ·) ha)
  have hτb : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((b.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom := by
    intro T h
    let x : (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩
    let x₀ : (schemeStack U.left.obj).toSchPseudofunctor.obj (.mk (op U.left.obj)) :=
      show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩
    have e : x ⟶ ((schemeStack U.left.obj).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
      homOfEq (yoneda.obj U.left.obj) (Category.comp_id h).symm
    refine (str_eq_of_hom 𝒳 ((b.app (.mk (op T))).toFunctor.map e)).trans ?_
    refine (str_eq_of_hom 𝒳 ((Cat.Hom.toNatIso (b.naturality h.op.toLoc)).hom.app _)).trans ?_
    exact (str_pullback 𝒳 h _).trans (congrArg (h ≫ ·) hb)
  let Pa := pointFunctor B S hS 𝒳 U.left.property U.hom.hom a hτa
  let Pb := pointFunctor B S hS 𝒳 U.left.property U.hom.hom b hτb
  let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
  let invGt : ToBigFppfObj B S hS 𝒳 ⥤ (toCatFiberedInGroupoids B S hS 𝒳).val.obj :=
    { obj := fun Z => toCatFiberedInGroupoidsObj B S hS Z
      map := fun {X Y} f => Gt.preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS X) ≫ f ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Y).symm)
      map_id := fun Z => by
        apply Gt.map_injective
        show Gt.map (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Z) ≫ 𝟙 Z ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Z).symm)) = Gt.map (𝟙 _)
        rw [Gt.map_preimage]
        simp
      map_comp := fun {X Y Z} f g => by
        apply Gt.map_injective
        show Gt.map (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS X) ≫ (f ≫ g) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Z).symm)) =
          Gt.map (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS X) ≫ f ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Y).symm) ≫
          Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Y) ≫ g ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Z).symm))
        rw [Gt.map_preimage, Functor.map_comp, Gt.map_preimage, Gt.map_preimage]
        simp [Category.assoc] }
  set Pa' := Pa ⋙ invGt with hPa'def
  set Pb' := Pb ⋙ invGt with hPb'def
  have hEq : invGt ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = toBigFppfProj B S hS 𝒳 := by
    refine CategoryTheory.Functor.ext (fun Z =>
      (toCatFiberedInGroupoids_p_obj B S hS Z).trans (toBigFppfProj_obj B S hS 𝒳 Z).symm) ?_
    intro Z W f
    generalize ((toCatFiberedInGroupoids_p_obj B S hS Z).trans
      (toBigFppfProj_obj B S hS 𝒳 Z).symm) = eZ
    generalize ((toCatFiberedInGroupoids_p_obj B S hS W).trans
      (toBigFppfProj_obj B S hS 𝒳 W).symm) = eW
    revert eZ eW
    show ∀ eZ : (invGt ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj Z =
        (toBigFppfProj B S hS 𝒳).obj Z,
      ∀ eW : (invGt ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj W =
        (toBigFppfProj B S hS 𝒳).obj W,
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (invGt.map f) =
        eqToHom eZ ≫ (toBigFppfProj B S hS 𝒳).map f ≫ eqToHom eW.symm
    rw [← toCatFiberedInGroupoidsToObj_comp_proj]
    intro eZ eW
    show (toBigFppfProj B S hS 𝒳).map (Gt.map (invGt.map f)) = _
    rw [show Gt.map (invGt.map f) =
      eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS Z) ≫ f ≫
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS W).symm from Gt.map_preimage _]
    have hmapEq : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (toBigFppfProj B S hS 𝒳).map (eqToHom h) =
            eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj h) := by
        intro X Y h
        cases h
        simp
    simp only [Functor.map_comp, hmapEq]
  have hPa' : Pa' ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = Over.map U.hom := by
    change (Pa ⋙ invGt) ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = _
    rw [Functor.assoc, hEq]
    exact pointFunctor_comp_proj B S hS 𝒳 U.left.property U.hom.hom a hτa
  have hPb' : Pb' ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = Over.map U.hom := by
    change (Pb ⋙ invGt) ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = _
    rw [Functor.assoc, hEq]
    exact pointFunctor_comp_proj B S hS 𝒳 U.left.property U.hom.hom b hτb
  have homLiftAux : ∀ {Z : Type (u + 1)} [Category Z]
      {p : Z ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      {F : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ Z}
      {Q : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hF : F ⋙ p = Q)
      {a b : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (k : a ⟶ b),
      p.IsHomLift (Q.map k) (F.map k) := by
    intro Z _ p F Q hF a b k
    subst hF
    exact (inferInstance : p.IsHomLift (p.map (F.map k)) (F.map k))
  have hvert : ∀ W, (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.val.p.IsHomLift (𝟙 ((Over.map U.hom).obj W))
      (eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
        ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))).hom := by
    intro W
    exact CategoryTheory.IsHomLift.eqToHom_domain_lift_id (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))
      ((Functor.congr_obj (Stacks.CategoryTheory.Over.iteratedSliceBackward_mk_id_comp_forget (B.obj hS))
        ((toCatFiberedInGroupoids B S hS 𝒳).val.p.obj (Pa'.obj W))).trans
        (Functor.congr_obj hPa' W))
  have hleft : ∀ {z z' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (ψ : z ⟶ z'),
      ((Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.map ψ).left = ψ := by
    intro z z' ψ
    show ((Over.iteratedSliceBackward (Over.mk (𝟙 (B.obj hS))) ⋙
      Over.forget (Over.mk (𝟙 (B.obj hS)))).map ψ) = ψ
    simp [Stacks.CategoryTheory.Over.iteratedSliceBackward_mk_id_comp_forget]
  have hleftObj : ∀ z : Stacks.AlgebraicGeometry.BigFppfOver B S hS,
      ((Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj z).left = z := by
    intro z
    exact Functor.congr_obj (Stacks.CategoryTheory.Over.iteratedSliceBackward_mk_id_comp_forget (B.obj hS)) z
  have hmapPa : ∀ {W W'} (g : W ⟶ W'),
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pa'.map g) =
        eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
          eqToHom (Functor.congr_obj hPa' W').symm := by
    intro W W' g
    rw [← CategoryTheory.Functor.comp_map]
    have hnat := (eqToHom hPa').naturality g
    simp only [eqToHom_app] at hnat
    have h2 := congrArg (fun φ : (Pa' ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj W ⟶
        (Over.map U.hom).obj W' => φ ≫ eqToHom (Functor.congr_obj hPa' W').symm) hnat
    simpa using h2
  have hmapPb : ∀ {W W'} (g : W ⟶ W'),
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pb'.map g) =
        eqToHom (Functor.congr_obj hPb' W) ≫ (Over.map U.hom).map g ≫
          eqToHom (Functor.congr_obj hPb' W').symm := by
    intro W W' g
    rw [← CategoryTheory.Functor.comp_map]
    have hnat := (eqToHom hPb').naturality g
    simp only [eqToHom_app] at hnat
    have h2 := congrArg (fun φ : (Pb' ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj W ⟶
        (Over.map U.hom).obj W' => φ ≫ eqToHom (Functor.congr_obj hPb' W').symm) hnat
    simpa using h2
  have heqRefl : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = X), eqToHom h = 𝟙 X := by
    intro X h
    cases h
    rfl
  have hcomm : ∀ {W W'} (g : W ⟶ W'),
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pa'.map g) ≫
        (eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
          ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm))).hom =
      (eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
          ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))).hom ≫
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pb'.map g) := by
    intro W W' g
    apply CategoryTheory.Comma.hom_ext
    · have step1 : ((Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pa'.map g) ≫
            (eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm))).hom).left =
          ((Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pa'.map g)).left ≫
            ((eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm))).hom).left := rfl
      have step2 : ((Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pa'.map g)).left ≫
            ((eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm))).hom).left =
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pa'.map g) ≫
            eqToHom ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm) := by
        congr 1
        rw [CategoryTheory.eqToIso.hom, CategoryTheory.Over.eqToHom_left]
        try rfl
      have step3 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pa'.map g) ≫
            eqToHom ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm) =
          (eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
            eqToHom (Functor.congr_obj hPa' W').symm) ≫
            eqToHom ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm) := by
        rw [hmapPa]
      have step4 : (eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
            eqToHom (Functor.congr_obj hPa' W').symm) ≫
            eqToHom ((Functor.congr_obj hPa' W').trans (Functor.congr_obj hPb' W').symm) =
          eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
            eqToHom (Functor.congr_obj hPb' W').symm := by
        simp [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans]
      have eWeq : congrArg Over.left (congrArg
            (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
            ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm)) =
          (Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm := rfl
      have step5 : eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
            eqToHom (Functor.congr_obj hPb' W').symm =
          eqToHom (congrArg Over.left (congrArg
              (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) ≫
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pb'.map g) := by
        have hCD : eqToHom ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm) ≫
              eqToHom (Functor.congr_obj hPb' W) =
            eqToHom (Functor.congr_obj hPa' W) :=
          (CategoryTheory.eqToHom_trans _ _).trans rfl
        calc eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g ≫
              eqToHom (Functor.congr_obj hPb' W').symm
            = (eqToHom (Functor.congr_obj hPa' W) ≫ (Over.map U.hom).map g) ≫
              eqToHom (Functor.congr_obj hPb' W').symm :=
            (CategoryTheory.Category.assoc _ _ _).symm
          _ = (eqToHom ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm) ≫
                eqToHom (Functor.congr_obj hPb' W) ≫ (Over.map U.hom).map g) ≫
              eqToHom (Functor.congr_obj hPb' W').symm :=
            congrArg (· ≫ eqToHom (Functor.congr_obj hPb' W').symm)
              (congrArg (· ≫ (Over.map U.hom).map g) hCD.symm)
          _ = eqToHom ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm) ≫
              (eqToHom (Functor.congr_obj hPb' W) ≫ (Over.map U.hom).map g ≫
                eqToHom (Functor.congr_obj hPb' W').symm) := by
            simp only [CategoryTheory.Category.assoc]
          _ = eqToHom (congrArg Over.left (congrArg
                (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
                ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) ≫
              (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pb'.map g) :=
            (congrArg (· ≫ (eqToHom (Functor.congr_obj hPb' W) ≫ (Over.map U.hom).map g ≫
                eqToHom (Functor.congr_obj hPb' W').symm)) (rfl :
              eqToHom ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm) =
                eqToHom (congrArg Over.left (congrArg
                  (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
                  ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))))).trans
            (congrArg (eqToHom (congrArg Over.left (congrArg
                  (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
                  ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) ≫ ·)
              (hmapPb g).symm)
      have step6 : eqToHom (congrArg Over.left (congrArg
              (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) ≫
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pb'.map g) =
          ((eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))).hom ≫
            (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pb'.map g)).left := by
        show eqToHom (congrArg Over.left (congrArg
              (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) ≫
            (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Pb'.map g) =
          ((eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj
              ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))).hom).left ≫
            ((Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor.map (Pb'.map g)).left
        rw [CategoryTheory.eqToIso.hom, CategoryTheory.Over.eqToHom_left]
        try rfl
      exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))
    · exact Limits.terminalIsTerminal.hom_ext _ _
  have hmapEq : ∀ {X Y : (toCatFiberedInGroupoids B S hS 𝒳).val.obj} (h : X = Y),
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (eqToHom h) =
          eqToHom (congrArg (toCatFiberedInGroupoids B S hS 𝒳).val.p.obj h) := by
    intro X Y h
    cases h
    simp
  have hIsHom : ∀ (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
      (hc_id : 𝒳.str ((c.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
      (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
        𝒳.str ((c.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
      (hobj : (pointFunctor B S hS 𝒳 U.left.property U.hom.hom c hτ).obj (Over.mk (𝟙 U.left)) =
        (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
          ToBigFppfObj B S hS 𝒳)),
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U)
        (eqToIso (congrArg (toCatFiberedInGroupoidsObj B S hS) hobj)).hom := by
    intro c hc_id hτ hobj
    have hb0' : (Over.map (ObjectProperty.homMk U.hom.hom)).obj (Over.mk (𝟙 U.left)) = U := by
      apply congrArg Over.mk
      rfl
    apply CategoryTheory.IsHomLift.of_fac' _ _ _
      ((toCatFiberedInGroupoids_p_obj B S hS
        ((pointFunctor B S hS 𝒳 U.left.property U.hom.hom c hτ).obj (Over.mk (𝟙 U.left)))).trans
        ((congrArg (·.base) (pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom c hτ
          (Over.mk (𝟙 U.left)))).trans hb0'))
      (toCatFiberedInGroupoids_p_obj B S hS
        (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
          ToBigFppfObj B S hS 𝒳))
    rw [CategoryTheory.eqToIso.hom, hmapEq]
    simp [toCatFiberedInGroupoids_p_obj, pointFunctor_obj, hb0']
  let y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS).val
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom).val.obj :=
    { obj := fun W => @Stacks.CategoryTheory.TwoFibreProductOver.mk _ _ _ _ _ _ _ _ (toCatFiberedInGroupoids B S hS 𝒳).val.p (toCatFiberedInGroupoids B S hS 𝒳).val.p (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))).val.val.p (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom.toFunctor ((Over.map U.hom).obj W) (Pa'.obj W) (Pb'.obj W) (Functor.congr_obj hPa' W) (Functor.congr_obj hPb' W) (eqToIso (congrArg (Over.iteratedSliceEquiv (Over.mk (𝟙 (B.obj hS)))).inverse.obj ((Functor.congr_obj hPa' W).trans (Functor.congr_obj hPb' W).symm))) (hvert W)
      map := fun {W W'} g => Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk ((Over.map U.hom).map g) (Pa'.map g) (Pb'.map g) (homLiftAux hPa' g) (homLiftAux hPb' g) (hcomm g)
      map_id := fun W => by
        apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · show Pa'.map (𝟙 W) = 𝟙 (Pa'.obj W)
          exact CategoryTheory.Functor.map_id Pa' W
        · show Pb'.map (𝟙 W) = 𝟙 (Pb'.obj W)
          exact CategoryTheory.Functor.map_id Pb' W
      map_comp := fun {W W' W''} g₁ g₂ => by
        apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · show Pa'.map (g₁ ≫ g₂) = Pa'.map g₁ ≫ Pa'.map g₂
          exact CategoryTheory.Functor.map_comp Pa' g₁ g₂
        · show Pb'.map (g₁ ≫ g₂) = Pb'.map g₁ ≫ Pb'.map g₂
          exact CategoryTheory.Functor.map_comp Pb' g₁ g₂ }
  refine ⟨y, ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun W => rfl) ?_
    intro W W' g
    show (Over.map U.hom).map g = eqToHom rfl ≫ (Over.map U.hom).map g ≫ eqToHom rfl
    simp
  · have hb0' : (Over.map (ObjectProperty.homMk U.hom.hom)).obj (Over.mk (𝟙 U.left)) = U := by
      apply congrArg Over.mk
      rfl
    have hobj : Pa.obj (Over.mk (𝟙 U.left)) =
        (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
          ToBigFppfObj B S hS 𝒳) := by
      rw [pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom a hτa]
      cases hb0'
      rfl
    exact ⟨eqToIso (congrArg (toCatFiberedInGroupoidsObj B S hS) hobj), hIsHom a ha hτa hobj⟩
  · have hb0' : (Over.map (ObjectProperty.homMk U.hom.hom)).obj (Over.mk (𝟙 U.left)) = U := by
      apply congrArg Over.mk
      rfl
    have hobj : Pb.obj (Over.mk (𝟙 U.left)) =
        (⟨⟨U, (b.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hb⟩ :
          ToBigFppfObj B S hS 𝒳) := by
      rw [pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom b hτb]
      cases hb0'
      rfl
    exact ⟨eqToIso (congrArg (toCatFiberedInGroupoidsObj B S hS) hobj), hIsHom b hb hτb hobj⟩


end HodgeAtoms.Stack.StacksBridge
