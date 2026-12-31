module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Bank case of `atlas_ident_rigid`: an endomorphism of an object of the two-fibre product
`S ×_W U` over a scheme `D` of the big site `B` is the identity, since transporting it to the
fibre of `toCatFiberedInGroupoids` and reflecting along the equivalence from the discrete
category `V` shows it comes from a morphism of a discrete category. -/
@[blueprint "atlas_ident_bank"]
theorem atlasIdent_bank
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    {D : Scheme.{u}} (hD : B.Contains D)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D⟩)
    (φ : y ⟶ y) :
    φ = 𝟙 _ := by
  -- The two-fibre product as a stack over `Spec K`, and the site object of `D` over it.
  set T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS :=
    Stacks.AlgebraicGeometry.siteObject B _ hS hD ((StackOver.twoFibreProduct νproj pHom).str y) with hT
  -- `y` as an object of the total category over `T`.
  set a : StacksBridge.ToBigFppfObj B (Spec (CommRingCat.of K)) hS (StackOver.twoFibreProduct νproj pHom) :=
    ⟨⟨T, y⟩, rfl⟩ with ha
  -- `φ` as a morphism in `ToBigFppfObj` over the identity of `T`.
  set θ0 : StacksBridge.ToBigFppfHom a a :=
    ⟨𝟙 a.base, φ ≫ (Cat.Hom.toNatIso
      ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId (.mk (op T.left.obj)))).inv.app y⟩ with hθ0
  set tot := StacksBridge.toCatFiberedInGroupoidsObj B _ hS a with htotdef
  have hobj : (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).obj tot = a :=
    StacksBridge.toCatFiberedInGroupoidsToObj_obj B _ hS a
  -- Transport `θ0` to an endomorphism of the image of `tot`, and pull it back to the total
  -- category along the identity equivalence `toCatFiberedInGroupoidsToObj`.
  set θ0' : (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).obj tot ⟶
      (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).obj tot :=
    eqToHom hobj ≫ θ0 ≫ eqToHom hobj.symm with hθ0'
  set θtot : tot ⟶ tot :=
    (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).preimage θ0' with hθtot
  have hθtotmap : (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).map θtot = θ0' :=
    CategoryTheory.Functor.map_preimage _ _
  have hpobj : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).obj tot = T :=
    (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS tot).trans
      (congrArg (·.base) hobj)
  have hθ0'base : θ0'.base =
      eqToHom (congrArg (·.base) hobj) ≫ 𝟙 a.base ≫ eqToHom (congrArg (·.base) hobj.symm) := by
    rw [hθ0']
    simp [hθ0, StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
  have hθlift : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift
      (𝟙 T) θtot := by
    refine CategoryTheory.IsHomLift.of_fac' _ (𝟙 T) θtot hpobj hpobj ?_
    have hbase := StacksBridge.toCatFiberedInGroupoidsToObj_map_base B _ hS θtot
    rw [hθtotmap, hθ0'base] at hbase
    apply (cancel_mono
      (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS tot))).mp
    apply (cancel_epi
      (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS tot).symm)).mp
    rw [← hbase]
    simp [eqToHom_trans]
  -- The corresponding object and morphism in the fibre over `T`.
  set aF : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T :=
    Functor.Fiber.mk hpobj with haF
  haveI : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift
      (𝟙 T) θtot := hθlift
  set θF : aF ⟶ aF := Functor.Fiber.homMk _ T θtot with hθFdef
  -- Transport along the equivalence `F T`: the conjugate is the identity.
  haveI : (F T).IsEquivalence := hF T
  haveI : (F T).EssSurj := CategoryTheory.Functor.IsEquivalence.essSurj
  set v := (F T).objPreimage aF with hv
  set i : (F T).obj v ≅ aF := (F T).objObjPreimageIso aF with hi
  set ψ : (F T).obj v ⟶ (F T).obj v := i.hom ≫ θF ≫ i.inv with hψdef
  have hψ0 : (F T).preimage ψ = 𝟙 v := Subsingleton.elim _ _
  have hψ : ψ = 𝟙 ((F T).obj v) := by
    rw [← Functor.map_preimage (F T) ψ, hψ0]
    simp
  have hθF : θF = 𝟙 aF := by
    have h : θF = i.inv ≫ ψ ≫ i.hom := by simp [hψdef]
    rw [h, hψ]
    simp
  have hobjF : Functor.Fiber.fiberInclusion.obj aF = tot := by
    rw [haF]
    exact CategoryTheory.Functor.Fiber.fiberInclusion_mk hpobj
  have htot : θtot = 𝟙 tot :=
    (by simp [hθFdef] :
      θtot = Functor.Fiber.fiberInclusion.map θF).trans
      ((by rw [hθF] :
        Functor.Fiber.fiberInclusion.map θF =
          Functor.Fiber.fiberInclusion.map (𝟙 aF)).trans
        (by rw [CategoryTheory.Functor.map_id]; congr 1 :
          Functor.Fiber.fiberInclusion.map (𝟙 aF) = 𝟙 tot))
  have hθ0eq : θ0 = 𝟙 a := by
    have h1 : θ0' = 𝟙 ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom)).obj tot) := by
      rw [← hθtotmap, htot]
      simp
    have h2 : θ0 = eqToHom hobj.symm ≫ θ0' ≫ eqToHom hobj := by
      rw [hθ0']
      simp [eqToHom_trans]
    rw [h2, h1]
    simp [eqToHom_trans]
  -- The fibre components agree; cancelling the `mapId` isomorphism gives `φ = 𝟙 y`.
  have hfiber : φ ≫ (Cat.Hom.toNatIso
        ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId (.mk (op T.left.obj)))).inv.app y
      = (Cat.Hom.toNatIso
        ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId (.mk (op T.left.obj)))).inv.app y := by
    obtain ⟨hfg, hf⟩ :=
      (Pseudofunctor.CoGrothendieck.Hom.ext_iff θ0 (𝟙 a)).mp hθ0eq
    rw [StacksBridge.toBigFppfObj_id_fiber] at hf
    first
      | exact hf
      | simpa using hf
      | simp only [eqToHom_refl] at hf
        exact hf.trans (Category.comp_id _)
      | simp only [eqToHom_refl] at hf
        rw [Category.comp_id] at hf
        exact hf
  have step1 : φ = (φ ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).inv.app y) ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).hom.app y :=
    (Category.comp_id φ).symm.trans
      ((congrArg (φ ≫ ·) (CategoryTheory.Iso.inv_hom_id_app _ _)).symm.trans
        (Category.assoc φ _ _).symm)
  have step2 : (φ ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).inv.app y) ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).hom.app y = (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).inv.app y ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).hom.app y := by
    rw [hfiber]
    rfl
  have step3 : (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).inv.app y ≫ (Cat.Hom.toNatIso
          ((StackOver.twoFibreProduct νproj pHom).X.toSchPseudofunctor.mapId
            (.mk (op T.left.obj)))).hom.app y = 𝟙 y :=
    CategoryTheory.Iso.inv_hom_id_app _ _
  exact step1.trans (step2.trans step3)

end HodgeAtoms.Stack.IntegralSubstack
