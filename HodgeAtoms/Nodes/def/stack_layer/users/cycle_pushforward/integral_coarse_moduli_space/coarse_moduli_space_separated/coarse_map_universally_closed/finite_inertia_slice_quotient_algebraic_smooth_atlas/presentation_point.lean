module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyInvariance
import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalCriteriaRepresentableSources
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDecent
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
import StacksFrontier.CategoryTheory.TwoFibreProductOverRetarget

/-!
# The scheme point of the presentation on the fixed site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation`: unpack the scheme
presentation clause of `AlgebraicGeometry.Stack.IsAlgebraicStack` for the restriction to the fixed
site `B0`, take the point of the presenting 1-morphism over its own scheme, and transport that
point to a strong transformation from the stack of the presenting scheme, packaged over the
terminal scheme.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Unpacking the presentation on the fixed site `B0`: algebraicity of the restriction of `𝒳` to
`B0` (in the sense of StacksFrontier) yields a scheme `Ua` in `B0`, a strong transformation
`p : h_Ua ⟶ W0` and its packaging `pOver` over the terminal scheme, such that the restriction of
`pOver` to `B0` is representable by algebraic spaces, surjective and smooth on representing
algebraic spaces. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_point"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_point
    (W0 : StackInGroupoids.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u}))
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0)
    (hAlg0 : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, u} B0 (⊤_ Scheme.{u}) hS0
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val) :
    ∃ (Ua : Scheme.{u}) (hUa : B0.Contains Ua)
      (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
      (pOver : StackOver.Hom
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳),
      HEq pOver.left p ∧
      ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
          B0 (⊤_ Scheme.{u}) hS0
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom),
        Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
            B0 (⊤_ Scheme.{u}) hS0
            (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
            (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
            hrep ∧
        Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
            B0 (⊤_ Scheme.{u}) hS0
            (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
            (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
            hrep := by
  set_option backward.isDefEq.respectTransparency false in
  exact (by
      subst h𝒳
      obtain ⟨hfib, -, -, U, f, hf_rep, hf_all⟩ := hAlg0
      -- The underlying scheme of the presenting object, and its structure map.
      set Ua : Scheme.{u} := U.left.obj with hUa_def
      set hUa : B0.Contains Ua := U.left.property with hUa_prop
      set z : Ua ⟶ ⊤_ Scheme.{u} := U.hom.hom with hz_def
      have hzterm : z = Limits.terminal.from Ua := Limits.terminal.hom_ext _ _
      -- The value of the presentation at the identity of `U`, destructured.
      set a0 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 :=
        (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
          (f.toFunctor.obj (Over.mk (𝟙 U))) with ha0_def
      have ha0base : a0.base = U := by
        have hw := Functor.congr_obj f.w (Over.mk (𝟙 U))
        rw [ha0_def, ← StacksBridge.toCatFiberedInGroupoids_p_obj_toObj]
        exact hw
      obtain ⟨⟨b0, β⟩, hβ⟩ := a0
      dsimp only at ha0base
      subst ha0base
      -- `β` is now an object over `Ua` with structure map `z`.
      have hβ' : 𝒳.str β = z := hβ
      -- The point transformation classified by `β`.
      set τ : (schemeStack Ua).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor :=
        pointTrans 𝒳.X.toSchPseudofunctor Ua β with hτ_def
      have hτ : ∀ (T : Scheme.{u}) (h : T ⟶ Ua),
          𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨h⟩⟩)) = h ≫ z := by
        intro T h
        refine (StacksBridge.str_pullback 𝒳 h β).trans ?_
        rw [hβ']
      -- The structure map of a point of the scheme stack over the terminal scheme.
      have hstrT : ∀ (T : Scheme.{u})
          (x : ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor).obj
            (.mk (op T))),
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))).str x =
            x.down.as ≫ Limits.terminal.from Ua := by
        intro T x
        show (StackOver.ofAlgSpace (Over.mk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
            (Limits.terminal.from Ua)))).str x =
          x.down.as ≫ Limits.terminal.from Ua
        rw [StackOver.ofAlgSpace_str]
        simp [pt, Pseudofunctor.ofPresheaf.objEquiv]
      have hXeq : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X = schemeStack Ua := rfl
      -- Package `τ` over the terminal scheme.
      set pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳 :=
        StackOver.Hom.mk' (show StackInGroupoids.Hom
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X 𝒳.X from τ)
          (by
            intro T x
            have hx : x = show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨x.down.as⟩⟩ := by
              obtain ⟨⟨h⟩⟩ := x
              rfl
            rw [hx, hτ T x.down.as, hstrT T _, hzterm]) with hpOver_def
      have hleft : HEq pOver.left τ := HEq.rfl
      -- The concrete comparison functor from the total category of the scheme stack to `Over U`.
      have hstr : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0)
          (x : ((Stacks.CategoryTheory.Pseudofunctor.restrict (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor)
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 (⊤_ Scheme.{u}) hS0)).obj (.mk (op W))),
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))).str x =
            x.down.as ≫ Limits.terminal.from Ua := by
        intro W x
        show (StackOver.ofAlgSpace (Over.mk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
            (Limits.terminal.from Ua)))).str x =
          x.down.as ≫ Limits.terminal.from Ua
        rw [StackOver.ofAlgSpace_str]
        simp [pt, Pseudofunctor.ofPresheaf.objEquiv]
      have hpt_obj : ∀ (a : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))),
          a.fiber.down.as ≫ Limits.terminal.from Ua = a.base.hom.hom :=
        fun a => (hstr a.base a.fiber).symm.trans a.str_eq
      have hpt_map : ∀ {a b : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))} (φ : a ⟶ b),
          a.fiber.down.as = φ.base.left.hom ≫ b.fiber.down.as :=
        fun φ => Discrete.eq_of_hom φ.fiber
      let K : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤ Over b0 :=
        { obj := fun a => Over.mk (Over.homMk (ObjectProperty.homMk a.fiber.down.as)
            (congrArg ObjectProperty.homMk
              ((congrArg (fun k => a.fiber.down.as ≫ k) hzterm).trans (hpt_obj a))))
          map := fun {a b} φ => Over.homMk φ.base (by
            apply Over.OverMorphism.ext
            exact congrArg ObjectProperty.homMk (hpt_map φ).symm)
          map_id := fun a => Over.OverMorphism.ext rfl
          map_comp := fun {a b c} φ ψ => Over.OverMorphism.ext rfl }
      have hKproj : K ⋙ Over.forget b0 =
          StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) := by
        rw [StacksBridge.toBigFppfProj_def]
        rfl
      have hFaithful : K.Faithful := ⟨fun {a b} φ ψ h => by
        have hbase : φ.base = ψ.base := congrArg (fun θ => θ.left) h
        refine StacksBridge.ToBigFppfHom.ext hbase ?_
        have : CategoryTheory.IsDiscrete ↑(((Stacks.CategoryTheory.Pseudofunctor.restrict (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor)
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 (⊤_ Scheme.{u}) hS0)).obj (.mk (op a.base))) :=
          inferInstanceAs (CategoryTheory.IsDiscrete ↑((Pseudofunctor.ofPresheaf
            (yoneda.obj Ua)).obj (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 (⊤_ Scheme.{u}) hS0).obj a.base)))))
        exact Subsingleton.elim _ _⟩
      have hFull : K.Full := ⟨fun {a b} ψ => by
        have hpt : a.fiber.down.as = ψ.left.left.hom ≫ b.fiber.down.as :=
          (congrArg (fun θ => θ.left.hom) ψ.w).symm
        refine ⟨⟨ψ.left, eqToHom (ULift.ext (Discrete.ext hpt))⟩, ?_⟩
        exact Over.OverMorphism.ext rfl⟩
      have hEssSurj : K.EssSurj := ⟨fun Y => by
        have htri : Y.hom.left.hom ≫ z = Y.left.hom.hom :=
          congrArg (fun θ => θ.hom) (Over.w Y.hom)
        let aY : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) :=
          ⟨⟨Y.left, ⟨⟨Y.hom.left.hom⟩⟩⟩, (hstr Y.left ⟨⟨Y.hom.left.hom⟩⟩).trans
            (by rw [← hzterm]; exact htri)⟩
        refine ⟨aY, ⟨eqToIso ?_⟩⟩
        exact congrArg Over.mk (Over.OverMorphism.ext rfl)⟩
      haveI : Functor.IsEquivalence K := ⟨hFaithful, hFull, hEssSurj⟩
      -- The two functors to compare, at the level of total categories of `ToBigFppfObj`s.
      set fT : Over b0 ⥤ StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 :=
        f.toFunctor ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳 with hfT_def
      set F1 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤
          StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 := K ⋙ fT with hF1_def
      set F2 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤
          StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳 :=
        StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver with hF2_def
      -- Both functors lie over the structure projection of the scheme stack.
      have hF1proj : F1 ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
          StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) := by
        rw [hF1_def, hfT_def, Functor.assoc, Functor.assoc,
          StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj, ← Functor.assoc]
        rw [Functor.assoc,
          show f.toFunctor ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B0 (⊤_ Scheme.{u}) hS0 b0).val.p from f.w]
        exact hKproj
      have hF2proj : F2 ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
          StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) :=
        StacksBridge.toBigFppfFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 pOver
      -- A functor lying strictly over a projection sends every morphism to a lift of its image.
      have isHomLift_map_aux : ∀ {F : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤
          StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳},
          F ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
            StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) →
          ∀ {a b} (k : a ⟶ b), (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map k) (F.map k) := by
        intro F hF a b k
        rw [← hF]
        exact inferInstanceAs ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
          ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).map (F.map k)) (F.map k))
      -- Two functors from a category with a terminal object into a fibred category, vertically
      -- isomorphic at the terminal object, are vertically isomorphic.
      have exists_verticalIso_aux : ∀ {F G : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤
          StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳}
          (hF : ∀ {a b} (k : a ⟶ b), (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map k) (F.map k))
          (hG : ∀ {a b} (k : a ⟶ b), (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map k) (G.map k))
          {T : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))} (hT : Limits.IsTerminal T)
          (θ₀ : F.obj T ⟶ G.obj T)
          (hθ₀ : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj T)) θ₀),
          ∃ θ : F ≅ G, ∀ a, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj a)) (θ.hom.app a) := by
        intro F G hF hG T hT θ₀ hθ₀
        have hp := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳
        have hFk : ∀ a, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map (hT.from a))
            (F.map (hT.from a) ≫ θ₀) := fun a => by
          have := hF (hT.from a)
          infer_instance
        have hGc : ∀ a, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsStronglyCartesian
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map (hT.from a))
            (G.map (hT.from a)) := fun a => by
          have := hG (hT.from a)
          exact hp.isStronglyCartesian_homLift _ _
        let θa : ∀ a, F.obj a ⟶ G.obj a := fun a => by
          have := hGc a
          have := hFk a
          exact Functor.IsStronglyCartesian.map (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳)
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map (hT.from a))
            (G.map (hT.from a))
            (g := 𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj a)) (Category.id_comp _).symm
            (F.map (hT.from a) ≫ θ₀)
        have hθa : ∀ a, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj a)) (θa a) := fun a => by
          have := hGc a
          have := hFk a
          exact Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ _
        have hfac : ∀ a, θa a ≫ G.map (hT.from a) = F.map (hT.from a) ≫ θ₀ := fun a => by
          have := hGc a
          have := hFk a
          exact Functor.IsStronglyCartesian.fac _ _ _ _ _
        have nat : ∀ {a b} (g : a ⟶ b), F.map g ≫ θa b = θa a ≫ G.map g := by
          intro a b g
          have := hGc b
          have := hθa a
          have := hθa b
          have := hF g
          have := hG g
          refine Functor.IsStronglyCartesian.ext (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳)
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map (hT.from b))
            (G.map (hT.from b))
            ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map g) ?_
          rw [Category.assoc, hfac, Category.assoc, ← G.map_comp, hT.hom_ext (g ≫ hT.from b)
            (hT.from a), hfac, ← Category.assoc, ← F.map_comp, hT.hom_ext (g ≫ hT.from b) (hT.from a)]
        have hiso : ∀ a, IsIso (θa a) := fun a => by
          have := hθa a
          have := hp.isStronglyCartesian_homLift
            (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj a)) (θa a)
          exact Functor.IsStronglyCartesian.isIso_of_base_isIso
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳)
            (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj a)) (θa a)
        let θ : F ⟶ G := { app := θa, naturality := fun _ _ g => nat g }
        have : IsIso θ := NatIso.isIso_of_isIso_app θ
        exact ⟨asIso θ, hθa⟩
      -- A morphism of total categories lies over an identity of bases when its base component does.
      have proj_isHomLift_of : ∀ {a b : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0 𝒳}
          (φ : a ⟶ b) {R R' : Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0} (f : R ⟶ R')
          (ha : a.base = R) (hb : b.base = R')
          (h : f = eqToHom ha.symm ≫ (show StacksBridge.ToBigFppfHom a b from φ).base ≫ eqToHom hb),
          (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift f φ :=
        fun {a b} φ {R R'} f ha hb h =>
          IsHomLift.of_fac' _ f φ ((StacksBridge.toBigFppfProj_obj B0 (⊤_ Scheme.{u}) hS0 𝒳 a).trans ha)
            ((StacksBridge.toBigFppfProj_obj B0 (⊤_ Scheme.{u}) hS0 𝒳 b).trans hb)
            (by rw [h, StacksBridge.toBigFppfProj_map]; simp)
      -- The terminal object of the total category of the scheme stack: the identity point over `b0`.
      set t0 : StacksBridge.ToBigFppfObj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))) :=
        ⟨⟨b0, ⟨⟨𝟙 Ua⟩⟩⟩, (hstr b0 ⟨⟨𝟙 Ua⟩⟩).trans (by
          show 𝟙 Ua ≫ Limits.terminal.from Ua = b0.hom.hom
          rw [Category.id_comp, ← hzterm, hz_def])⟩ with ht0_def
      have ht0fiber : t0.fiber.down.as = 𝟙 Ua := rfl
      have ht0 : Limits.IsTerminal t0 := by
        refine Limits.IsTerminal.ofUniqueHom (fun a =>
          (⟨(K.obj a).hom, homOfEq (yoneda.obj Ua) (by
            show a.fiber.down.as = a.fiber.down.as ≫ 𝟙 Ua
            simp)⟩ :
            StacksBridge.ToBigFppfHom a t0)) ?_
        intro a m
        refine StacksBridge.ToBigFppfHom.ext ?_ ?_
        · apply Over.OverMorphism.ext
          have h1 : m.base.left.hom = a.fiber.down.as := by
            have h2 := hpt_map m
            rw [ht0fiber, Category.comp_id] at h2
            exact h2.symm
          exact congrArg ObjectProperty.homMk h1
        · have : CategoryTheory.IsDiscrete ↑(((Stacks.CategoryTheory.Pseudofunctor.restrict (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor)
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 (⊤_ Scheme.{u}) hS0)).obj (.mk (op a.base))) :=
            inferInstanceAs (CategoryTheory.IsDiscrete ↑((Pseudofunctor.ofPresheaf
              (yoneda.obj Ua)).obj (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 (⊤_ Scheme.{u}) hS0).obj a.base)))))
          exact Subsingleton.elim _ _
      have hKt0 : K.obj t0 = Over.mk (𝟙 b0) :=
        congrArg Over.mk (Over.OverMorphism.ext rfl)
      have hF1t0 : F1.obj t0 = ⟨⟨b0, β⟩, hβ⟩ := by
        show (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
          (f.toFunctor.obj (K.obj t0)) = _
        rw [hKt0]
        exact ha0_def.symm
      obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : F1.obj t0 ⟶ F2.obj t0,
          (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift (𝟙 b0) θ₀ := by
        rw [hF1t0, hF2_def, StacksBridge.toBigFppfFunctor_obj]
        refine ⟨⟨𝟙 b0, (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op Ua)))).inv.app β ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op Ua)))).toFunctor.map
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op Ua)))).inv.app β)⟩, ?_⟩
        exact proj_isHomLift_of _ (𝟙 b0) rfl rfl (by simp)
      have hθ₀' : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
          (𝟙 ((StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj t0)) θ₀ := by
        rw [StacksBridge.toBigFppfProj_obj]
        exact hθ₀
      obtain ⟨θ, hθ⟩ := exists_verticalIso_aux (isHomLift_map_aux hF1proj)
        (isHomLift_map_aux hF2proj) ht0 θ₀ hθ₀'
      -- The comparison of the two 2-fibre products, for every scheme-valued point `y`.
      have hchain : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0)
          (y : Stacks.AlgebraicGeometry.BigFppfOver B0 V.left.obj V.left.property ⥤
            (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
          (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
            Over.map V.hom),
          Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
              (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p y
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B0 (⊤_ Scheme.{u}) hS0 b0).val.p
              (Stacks.CategoryTheory.CatFiberedInGroupoids.mk
                (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val hfib).val.p
              y f.toFunctor)) := by
        intro V y hy
        set SrcP := (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p with hSrcP_def
        set TgtP := (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p with hTgtP_def
        set FibP := (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B0 (⊤_ Scheme.{u}) hS0 b0).val.p with hFibP_def
        set TgtP' := (Stacks.CategoryTheory.CatFiberedInGroupoids.mk
          (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val hfib).val.p with hTgtP'_def
        set y' := y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳 with hy'_def
        have hGp𝒴 : StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳 ⋙
            StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 = TgtP :=
          StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳
        have hGp𝒮 : StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙
            StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) = SrcP :=
          StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 _
        have hy' : y' ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 = Over.map V.hom := by
          rw [hy'_def, Functor.assoc, hGp𝒴, hy]
        have hpSrc : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p) := by
          rw [StacksBridge.toCatFiberedInGroupoids_val]
          exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 _
        have hpTgt : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p) := by
          rw [StacksBridge.toCatFiberedInGroupoids_val]
          exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳
        have hpProj𝒳 := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳
        have hpProj𝒮 := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
        -- Step 1: retarget along `ToObj𝒳`.
        have step1 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP TgtP y
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                  (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙
                StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳)) :=
          Stacks.CategoryTheory.TwoFibreProductOver.mapBaseFstEquivalenceOver (G := y)
            (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver))
            (b := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳) hGp𝒴
        -- Step 2: replace the hom functor of the bridge map by `ToObj𝒮 ⋙ F2`.
        have hFG : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙
            StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
            StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2 :=
          StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B0 (⊤_ Scheme.{u}) hS0 pOver
        have step2 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                  (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙
                StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2)) := by
          rw [hFG]
          exact Stacks.StacksRepresentableCFG.EquivalenceOver.refl _
        -- Step 3: replace `F2` by `F1` along `θ`, whiskered by `ToObj𝒮`.
        set θ' : (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1) ≅
            (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2) :=
          NatIso.ofComponents (fun b => θ.app
            ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj b))
            (fun {a b} φ => θ.hom.naturality _) with hθ'_def
        have hθ' : ∀ b, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
            (𝟙 (SrcP.obj b)) (θ'.hom.app b) := by
          intro b
          rw [show SrcP.obj b =
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
                ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                  (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj b) from
            (Functor.congr_obj hGp𝒮 b).symm]
          exact hθ _
        -- The functor between the two 2-fibre products induced by `θ'` on the second leg.
        let Φ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2) ⥤
            Stacks.CategoryTheory.TwoFibreProductOver (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1) :=
        { obj := fun R =>
            { base := R.base
              x := R.x
              y := R.y
              hx := R.hx
              hy := R.hy
              iso := R.iso ≪≫ (θ'.app R.y).symm
              vertical := by
                have h1 := R.vertical
                have h2 : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
                    (𝟙 R.base) (θ'.inv.app R.y) := by
                  rw [← R.hy]
                  have hθ'app : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
                      (𝟙 (SrcP.obj R.y)) (θ'.app R.y).hom := hθ' R.y
                  exact IsHomLift.lift_id_inv _ _ (θ'.app R.y)
                simpa using IsHomLift.comp
                  (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) (𝟙 R.base) (𝟙 R.base)
                  R.iso.hom (θ'.inv.app R.y) }
          map := fun {R R'} φ =>
            { hbase := φ.hbase
              a := φ.a
              b := φ.b
              ha := φ.ha
              hb := φ.hb
              w := by
                have hw : y'.map φ.a ≫ R'.iso.hom = R.iso.hom ≫
                    (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b := φ.w
                change y'.map φ.a ≫ (R'.iso.hom ≫ θ'.inv.app R'.y) =
                  (R.iso.hom ≫ θ'.inv.app R.y) ≫
                    (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b
                calc y'.map φ.a ≫ (R'.iso.hom ≫ θ'.inv.app R'.y)
                    = (y'.map φ.a ≫ R'.iso.hom) ≫ θ'.inv.app R'.y := (Category.assoc _ _ _).symm
                  _ = (R.iso.hom ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b) ≫
                        θ'.inv.app R'.y := congrArg (· ≫ θ'.inv.app R'.y) hw
                  _ = R.iso.hom ≫ ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b ≫
                        θ'.inv.app R'.y) := Category.assoc _ _ _
                  _ = R.iso.hom ≫ (θ'.inv.app R.y ≫
                        (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                          (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b) :=
                      congrArg (R.iso.hom ≫ ·) (θ'.inv.naturality φ.b)
                  _ = (R.iso.hom ≫ θ'.inv.app R.y) ≫
                        (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                          (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b :=
                      (Category.assoc _ _ _).symm }
          map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
        let Φinv : Stacks.CategoryTheory.TwoFibreProductOver (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1) ⥤
            Stacks.CategoryTheory.TwoFibreProductOver (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2) :=
        { obj := fun R =>
            { base := R.base
              x := R.x
              y := R.y
              hx := R.hx
              hy := R.hy
              iso := R.iso ≪≫ (θ'.app R.y)
              vertical := by
                have h1 := R.vertical
                have h2 : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
                    (𝟙 R.base) (θ'.hom.app R.y) := by
                  rw [← R.hy]
                  exact hθ' R.y
                simpa using IsHomLift.comp
                  (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) (𝟙 R.base) (𝟙 R.base)
                  R.iso.hom (θ'.hom.app R.y) }
          map := fun {R R'} φ =>
            { hbase := φ.hbase
              a := φ.a
              b := φ.b
              ha := φ.ha
              hb := φ.hb
              w := by
                have hw : y'.map φ.a ≫ R'.iso.hom = R.iso.hom ≫
                    (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b := φ.w
                change y'.map φ.a ≫ (R'.iso.hom ≫ θ'.hom.app R'.y) =
                  (R.iso.hom ≫ θ'.hom.app R.y) ≫
                    (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b
                calc y'.map φ.a ≫ (R'.iso.hom ≫ θ'.hom.app R'.y)
                    = (y'.map φ.a ≫ R'.iso.hom) ≫ θ'.hom.app R'.y := (Category.assoc _ _ _).symm
                  _ = (R.iso.hom ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b) ≫
                        θ'.hom.app R'.y := congrArg (· ≫ θ'.hom.app R'.y) hw
                  _ = R.iso.hom ≫ ((StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map φ.b ≫
                        θ'.hom.app R'.y) := Category.assoc _ _ _
                  _ = R.iso.hom ≫ (θ'.hom.app R.y ≫
                        (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                          (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b) :=
                      congrArg (R.iso.hom ≫ ·) (θ'.hom.naturality φ.b)
                  _ = (R.iso.hom ≫ θ'.hom.app R.y) ≫
                        (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                          (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map φ.b :=
                      (Category.assoc _ _ _).symm }
          map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
        have step3 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1)) := {
          hom := ⟨Φ, rfl⟩
          inv := ⟨Φinv, rfl⟩,
          unitIso := NatIso.ofComponents
            (fun R => Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical (U := R.base) (Iso.refl R.x) (Iso.refl R.y)
              (IsHomLift.id R.hx) (IsHomLift.id R.hy) (by
                change y'.map (𝟙 R.x) ≫ (R.iso.hom ≫ θ'.inv.app R.y) ≫ θ'.hom.app R.y =
                  R.iso.hom ≫ (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                    (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F2).map (𝟙 R.y)
                simp))
            (fun {R R'} φ => Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' (by
              change φ.a ≫ 𝟙 R'.x = 𝟙 R.x ≫ φ.a
              simp) (by
              change φ.b ≫ 𝟙 R'.y = 𝟙 R.y ≫ φ.b
              simp)),
          counitIso := NatIso.ofComponents
            (fun R => Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical (U := R.base) (Iso.refl R.x) (Iso.refl R.y)
              (IsHomLift.id R.hx) (IsHomLift.id R.hy) (by
                change y'.map (𝟙 R.x) ≫ R.iso.hom =
                  ((R.iso.hom ≫ θ'.hom.app R.y) ≫ θ'.inv.app R.y) ≫
                    (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1).map (𝟙 R.y)
                simp))
            (fun {R R'} φ => Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' (by
              change φ.a ≫ 𝟙 R'.x = 𝟙 R.x ≫ φ.a
              simp) (by
              change φ.b ≫ 𝟙 R'.y = 𝟙 R.y ≫ φ.b
              simp)),
          unit_over := by
            refine Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ (fun R => ?_)
            refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
            simp only [Category.id_comp, eqToHom_trans]
            exact (eqToHom_refl _ _).symm
          counit_over := by
            refine Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ (fun R => ?_)
            refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
            simp only [Category.id_comp, eqToHom_trans]
            exact (eqToHom_refl _ _).symm }
        -- Step 4: precompose along `ToObj𝒮`, then along `K`.
        have hF1comp : (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1) ⋙
            StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 = SrcP := by
          rw [Functor.assoc, hF1proj]
          exact hGp𝒮
        have hf1 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
            (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1))) :=
          Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _ hpSrc hpProj𝒳 hy'
            hF1comp
        have hf2 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' F1)) :=
          Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _ hpProj𝒮 hpProj𝒳 hy'
            hF1proj
        have step4 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) SrcP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ F1))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' F1) :=
          Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hf1 hf2
            (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd y' F1
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))) hGp𝒮)
            (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd_comp_fst y' F1
              (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))) hGp𝒮)
            (Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeSnd
              (Stacks.AlgebraicGeometry.Stack.overMap_isFiberedInGroupoids V.hom) hpSrc hpProj𝒮 hGp𝒮 hF1proj)
        have hfTproj : fT ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
            Over.forget b0 := by
          rw [hfT_def, Functor.assoc, hGp𝒴]
          exact f.w
        have hf3 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
            (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' (K ⋙ fT))) :=
          Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _ hpProj𝒮 hpProj𝒳 hy'
            hF1proj
        have hpFib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids FibP) :=
          Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget b0
        have hpTgt' : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids TgtP') := hpTgt
        have hf4 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) FibP TgtP' y
            f.toFunctor)) :=
          Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y _ hpFib hpTgt' hy f.w
        have step5 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
                (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' (K ⋙ fT))
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) FibP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' fT) :=
          Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hf3
            (Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _ hpFib hpProj𝒳 hy'
              hfTproj)
            (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd y' fT K hKproj)
            (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd_comp_fst y' fT K hKproj)
            (Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeSnd
              (Stacks.AlgebraicGeometry.Stack.overMap_isFiberedInGroupoids V.hom) hpProj𝒮 hpFib hKproj
              hfTproj)
        have step6 : Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) FibP
              (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y' fT)
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom) FibP TgtP' y f.toFunctor) :=
          Stacks.CategoryTheory.TwoFibreProductOver.unmapBaseFstEquivalenceOver (G := y) (F := f.toFunctor)
            (b := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳) hGp𝒴
        exact ⟨step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))⟩
      -- Final assembly.
      refine ⟨Ua, hUa, τ, pOver, hleft, ?_⟩
      have hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B0 (⊤_ Scheme.{u}) hS0
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom := by
        intro V _ _ y hy
        obtain ⟨F, hF, ⟨hE⟩⟩ := hf_rep V y hy
        obtain ⟨hch⟩ := hchain V y hy
        exact ⟨F, hF, ⟨hch.trans hE⟩⟩
      refine ⟨hrep, ?_, ?_⟩
      · intro V y hy F hF hE
        obtain ⟨hch⟩ := hchain V y hy
        obtain ⟨hE⟩ := hE
        exact (hf_all V y hy F hF ⟨hch.symm.trans hE⟩).1
      · intro V y hy F hF hE
        obtain ⟨hch⟩ := hchain V y hy
        obtain ⟨hE⟩ := hE
        exact (hf_all V y hy F hF ⟨hch.symm.trans hE⟩).2
    )
end HodgeAtoms.Stack


