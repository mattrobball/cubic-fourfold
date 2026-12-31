module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme-valued point of the self-fibre product of the bridge stack over the base point
stack is a pair of maps `a, b : h_U ⟶ 𝒳` over `U` whose objects at the identity have structure
map `U ⟶ S`, and the two components of the point are isomorphic to those objects. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.exists_pair_of_point"]
theorem exists_pair_of_point_twoFibreProduct (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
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
          (⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS)).hom.hom).val.p = Over.map U.hom) :
    ∃ (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
      (ha : 𝒳.str ((a.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
      (hb : 𝒳.str ((b.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom),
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
  have key : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
        (toCatFiberedInGroupoids B S hS 𝒳).val.obj)
      (hW : W ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = Over.map U.hom),
      ∃ (a : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
        (ha : 𝒳.str ((a.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) =
          U.hom.hom),
        ∃ e : (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U W hW).val ≅
          (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (a.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, ha⟩ :
            ToBigFppfObj B S hS 𝒳)),
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom := by
    intro W hW
    let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
    have hGp : Gt ⋙ toBigFppfProj B S hS 𝒳 =
        (toCatFiberedInGroupoids B S hS 𝒳).val.p :=
      toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
    let W' := W ⋙ Gt
    have hW' : W' ⋙ toBigFppfProj B S hS 𝒳 = Over.map U.hom := by
      change (W ⋙ Gt) ⋙ toBigFppfProj B S hS 𝒳 = _
      rw [Functor.assoc, hGp, hW]
    let one : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property := Over.mk (𝟙 _)
    obtain ⟨Y, hY⟩ : ∃ Y, W'.obj one = Y := ⟨_, rfl⟩
    have hYb : Y.base = (Over.map U.hom).obj one := by
      rw [← hY, ← toBigFppfProj_obj B S hS 𝒳]
      exact Functor.congr_obj hW' one
    obtain ⟨⟨b, β⟩, hβ⟩ := Y
    subst hYb
    let τ := pointTrans 𝒳.X.toSchPseudofunctor U.left.obj β
    have hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
        𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom := by
      intro T h
      refine (str_pullback 𝒳 h β).trans ?_
      rw [hβ]
      simp [one]
    have hb0 : (Over.map U.hom).obj one = U := by
      apply congrArg Over.mk
      simp [one]
    have homLiftAux : ∀ {F : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
          ToBigFppfObj B S hS 𝒳}
        {Q : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS}
        (hF : F ⋙ toBigFppfProj B S hS 𝒳 = Q)
        {a b : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (k : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift (Q.map k) (F.map k) := by
      intro F Q hF a b k
      subst hF
      exact (inferInstance : (toBigFppfProj B S hS 𝒳).IsHomLift
        ((toBigFppfProj B S hS 𝒳).map (F.map k)) (F.map k))
    have homLiftOf : ∀ {a b : ToBigFppfObj B S hS 𝒳} (φ : a ⟶ b)
        {R R' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : R ⟶ R') (ha : a.base = R) (hb : b.base = R')
        (h : f = eqToHom ha.symm ≫ (show ToBigFppfHom a b from φ).base ≫ eqToHom hb),
        (toBigFppfProj B S hS 𝒳).IsHomLift f φ := by
      intro a b φ R R' f ha hb h
      exact IsHomLift.of_fac' _ f φ
        ((toBigFppfProj_obj B S hS 𝒳 a).trans ha) ((toBigFppfProj_obj B S hS 𝒳 b).trans hb)
        (by rw [h, toBigFppfProj_map]; simp)
    have vertIso : ∀ {F G : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
          ToBigFppfObj B S hS 𝒳}
        (hF : ∀ {a b : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (k : a ⟶ b),
          (toBigFppfProj B S hS 𝒳).IsHomLift ((Over.map U.hom).map k) (F.map k))
        (hG : ∀ {a b : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property} (k : a ⟶ b),
          (toBigFppfProj B S hS 𝒳).IsHomLift ((Over.map U.hom).map k) (G.map k))
        (θ₀ : F.obj one ⟶ G.obj one)
        (hθ₀ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map U.hom).obj one)) θ₀),
        ∃ θ : F ≅ G, ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift
          (𝟙 ((Over.map U.hom).obj a)) (θ.hom.app a) := by
      intro F G hF hG θ₀ hθ₀
      have hp := toBigFppfProj_isFiberedInGroupoids B S hS 𝒳
      have hFk : ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift
          ((Over.map U.hom).map (Over.mkIdTerminal.from a)) (F.map (Over.mkIdTerminal.from a) ≫ θ₀) :=
        fun a => by
          haveI := hF (Over.mkIdTerminal.from a)
          haveI := hθ₀
          exact CategoryTheory.IsHomLift.comp_lift_id_right' _ _ _ ((Over.map U.hom).obj one) θ₀
      have hGc : ∀ a, (toBigFppfProj B S hS 𝒳).IsStronglyCartesian
          ((Over.map U.hom).map (Over.mkIdTerminal.from a)) (G.map (Over.mkIdTerminal.from a)) :=
        fun a => by have := hG (Over.mkIdTerminal.from a); exact hp.isStronglyCartesian_homLift _ _
      let θa : ∀ a, F.obj a ⟶ G.obj a := fun a => by
        have := hGc a
        have := hFk a
        exact Functor.IsStronglyCartesian.map (toBigFppfProj B S hS 𝒳) ((Over.map U.hom).map (Over.mkIdTerminal.from a))
          (G.map (Over.mkIdTerminal.from a))
          (g := 𝟙 ((Over.map U.hom).obj a)) (Category.id_comp _).symm
          (F.map (Over.mkIdTerminal.from a) ≫ θ₀)
      have hθa : ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map U.hom).obj a)) (θa a) :=
        fun a => by
          have := hGc a
          have := hFk a
          exact Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ _
      have hfac : ∀ a, θa a ≫ G.map (Over.mkIdTerminal.from a) =
          F.map (Over.mkIdTerminal.from a) ≫ θ₀ := fun a => by
        have := hGc a
        have := hFk a
        exact Functor.IsStronglyCartesian.fac _ _ _ _ _
      have nat : ∀ {a b : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
          (g : a ⟶ b), F.map g ≫ θa b = θa a ≫ G.map g := by
        intro a b g
        have := hGc b
        have := hθa a
        have := hF g
        have := hG g
        refine Functor.IsStronglyCartesian.ext (toBigFppfProj B S hS 𝒳) ((Over.map U.hom).map (Over.mkIdTerminal.from b))
          (G.map (Over.mkIdTerminal.from b)) ((Over.map U.hom).map g) ?_
        rw [Category.assoc, hfac, Category.assoc, ← G.map_comp,
          Over.mkIdTerminal.hom_ext (g ≫ Over.mkIdTerminal.from b) (Over.mkIdTerminal.from a),
          hfac, ← Category.assoc, ← F.map_comp,
          Over.mkIdTerminal.hom_ext (g ≫ Over.mkIdTerminal.from b) (Over.mkIdTerminal.from a)]
      have hiso : ∀ a, IsIso (θa a) := fun a => by
        haveI := hθa a
        haveI := hp.isStronglyCartesian_homLift (𝟙 ((Over.map U.hom).obj a)) (θa a)
        exact Functor.IsStronglyCartesian.isIso_of_base_isIso (toBigFppfProj B S hS 𝒳)
          (𝟙 ((Over.map U.hom).obj a)) (θa a)
      let θ : F ⟶ G := { app := θa, naturality := fun _ _ g => nat g }
      have : IsIso θ := NatIso.isIso_of_isIso_app θ
      exact ⟨asIso θ, hθa⟩
    refine ⟨τ, by simpa using hτ U.left.obj (𝟙 _), ?_⟩
    let P := pointFunctor B S hS 𝒳 U.left.property U.hom.hom τ hτ
    have hP : P ⋙ toBigFppfProj B S hS 𝒳 = Over.map U.hom :=
      pointFunctor_comp_proj B S hS 𝒳 U.left.property U.hom.hom τ hτ
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : W'.obj one ⟶ P.obj one,
        (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map U.hom).obj one)) θ₀ := by
      rw [hY, show P.obj one = _ from
        pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom τ hτ one]
      let φ : ToBigFppfHom (⟨⟨(Over.map U.hom).obj one, β⟩, hβ⟩ : ToBigFppfObj B S hS 𝒳)
          { base := (Over.map (ObjectProperty.homMk U.hom.hom)).obj one
            fiber := (τ.app (.mk (op one.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (one.left.obj ⟶ U.left.obj)) from ⟨⟨one.hom.hom⟩⟩)
            str_eq := hτ _ _ } :=
        ⟨𝟙 _, (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op U.left.obj)))).toFunctor.map
            ((Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β)⟩
      exact ⟨φ, homLiftOf φ _ rfl rfl (by simp; rfl)⟩
    obtain ⟨θ, hθ⟩ := vertIso (homLiftAux hW') (homLiftAux hP) θ₀ hθ₀
    have hb0' : (Over.map (ObjectProperty.homMk U.hom.hom)).obj one = U := by
      apply congrArg Over.mk
      rfl
    have hPobj : P.obj one = Gt.obj (toCatFiberedInGroupoidsObj B S hS
        (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
          by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳)) := by
      rw [pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom τ hτ one,
        toCatFiberedInGroupoidsToObj_obj]
      cases hb0'
      rfl
    let φ' : Gt.obj (W.obj one) ⟶ Gt.obj (toCatFiberedInGroupoidsObj B S hS
        (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
          by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳)) :=
      θ.hom.app one ≫ eqToHom hPobj
    haveI : IsIso φ' := by
      show IsIso (θ.hom.app one ≫ eqToHom hPobj)
      infer_instance
    haveI : IsIso (Gt.preimage φ') := by
      haveI : Gt.ReflectsIsomorphisms := inferInstance
      haveI : IsIso (Gt.map (Gt.preimage φ')) := by
        rw [Gt.map_preimage]
        infer_instance
      exact isIso_of_reflects_iso (Gt.preimage φ') Gt
    have hmapEqProj : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (toBigFppfProj B S hS 𝒳).map (eqToHom h) =
            eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj h) := by
      intro X Y h
      cases h
      simp
    haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map U.hom).obj one)) (θ.hom.app one) :=
      hθ one
    have hfacproj := CategoryTheory.IsHomLift.fac' (toBigFppfProj B S hS 𝒳)
      (𝟙 ((Over.map U.hom).obj one)) (θ.hom.app one)
    have h1 : (Gt ⋙ toBigFppfProj B S hS 𝒳).map (Gt.preimage φ') =
        eqToHom ((toBigFppfProj_obj B S hS 𝒳 (W'.obj one)).trans
          (congrArg (·.base) hY)) ≫ 𝟙 ((Over.map U.hom).obj one) ≫
        eqToHom ((congrArg (·.base)
          (pointFunctor_obj B S hS 𝒳 U.left.property U.hom.hom τ hτ one)).symm.trans
          (toBigFppfProj_obj B S hS 𝒳 (P.obj one)).symm) ≫
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj hPobj) := by
      show (toBigFppfProj B S hS 𝒳).map (Gt.map (Gt.preimage φ')) = _
      rw [show Gt.map (Gt.preimage φ') = θ.hom.app one ≫ eqToHom hPobj from Gt.map_preimage _]
      simp only [Functor.map_comp, hmapEqProj, hfacproj, CategoryTheory.Category.assoc,
        CategoryTheory.eqToHom_trans, toBigFppfProj_obj, hY]
    refine ⟨asIso (Gt.preimage φ'), ?_⟩
    show (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) (Gt.preimage φ')
    apply CategoryTheory.IsHomLift.of_fac' _ _ _
      (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U W hW).property
      (toCatFiberedInGroupoids_p_obj B S hS
        (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
          by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳))
    have hnat := (eqToHom (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm).naturality
      (Gt.preimage φ')
    simp only [eqToHom_app] at hnat
    have h2 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map (Gt.preimage φ') ≫
          eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
            (toCatFiberedInGroupoidsObj B S hS
              (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
                by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳))) =
        eqToHom (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U W hW).property ≫
          𝟙 U ≫ eqToHom (toCatFiberedInGroupoids_p_obj B S hS
              (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
                by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳)).symm ≫
          eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
            (toCatFiberedInGroupoidsObj B S hS
              (⟨⟨U, (τ.app (.mk (op U.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
                by simpa using hτ U.left.obj (𝟙 _)⟩ : ToBigFppfObj B S hS 𝒳))) := by
      rw [hnat, h1]
      simp [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans,
        ← CategoryTheory.Functor.comp_obj, toCatFiberedInGroupoidsToObj_comp_proj,
        toCatFiberedInGroupoids_p_obj, toBigFppfProj_obj, hY]
    exact (cancel_mono _).mp h2
  obtain ⟨a, ha, e₁, he₁⟩ := key (Y₁' y) (h1' hy)
  obtain ⟨b, hb, e₂, he₂⟩ := key (Y₂' y) (h2' hy)
  exact ⟨a, b, ha, hb, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩

end HodgeAtoms.Stack.StacksBridge
