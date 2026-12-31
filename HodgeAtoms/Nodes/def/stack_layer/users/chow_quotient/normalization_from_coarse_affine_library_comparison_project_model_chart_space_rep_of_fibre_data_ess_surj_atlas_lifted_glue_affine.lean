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
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.map_comp_iso_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import StacksFrontier.AlgebraicGeometry.Gluing.AffineCompatible
import StacksFrontier.AlgebraicGeometry.Limits.ContainingRangeAtStep
public import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_c
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_t
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_pull
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_indep
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_compat_phi

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private noncomputable def glueUniversalObj
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj
      ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ :=
  (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩)))

private theorem glueAffineIso
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (ξ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj
      ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩)
    (hGobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj ξ)
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (Uz : ∀ z : Z, Z.Opens)
    (hUzAff : ∀ z : Z, AlgebraicGeometry.IsAffineOpen (Uz z))
    (hUzMem : ∀ z : Z, z ∈ Uz z)
    (xz : ∀ z : Z, (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (xzIso : ∀ z : Z, (G (op (Uz z).toScheme)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj
          (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (Uz z).toScheme))) from ⟨⟨xz z⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op).obj y)
    (x : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (hx : ∀ z : Z, (Uz z).ι ≫ x = xz z)
    (C : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj
          ((G (op S2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
            from ⟨⟨m⟩⟩)))
    (hCform : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      C t m = eqToIso (hGobj (op S1) (t ≫ m)) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (show S2 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
          (show S1 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app
          ξ ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso
          (eqToIso (hGobj (op S2) m).symm))
    (Tiso : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (t ≫ s).op).obj y)
    (hTform : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      Tiso t s m φ = C t m ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso φ ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op t.op (t ≫ s).op rfl).app y).symm)
    (ψiso : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y))
    (hψform : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      ψiso a z h hh = (C a x).symm ≪≫
        eqToIso (congrArg (fun v : T' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op T')).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T')))
            from ⟨⟨v⟩⟩)) (show a ≫ x = h ≫ xz z by rw [← hh, CategoryTheory.Category.assoc, hx z])) ≪≫
        Tiso h ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
        eqToIso (congrArg (fun v : T' ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (show h ≫ ((Uz z).ι ≫ q) = a ≫ q by rw [← CategoryTheory.Category.assoc, hh])) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op a.op (a ≫ q).op rfl).app y)
    (hψpull : ∀ {T' T'' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a) (b : T'' ⟶ T'),
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a z h hh).hom T'' b (b ≫ a) (b ≫ a) rfl rfl =
        (ψiso (b ≫ a) z (b ≫ h) (by rw [CategoryTheory.Category.assoc, hh])).hom)
    (hψindep : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z z' : Z) (h : T' ⟶ (Uz z).toScheme)
      (h' : T' ⟶ (Uz z').toScheme) (hh : h ≫ (Uz z).ι = a) (hh' : h' ≫ (Uz z').ι = a),
      (ψiso a z h hh).hom = (ψiso a z' h' hh').hom) :
    ∃ φiso : (G (op Z)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
          from ⟨⟨x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y,
      ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
        (hh : h ≫ (Uz z).ι = a),
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).map φiso.hom =
          (ψiso a z h hh).hom := by
  -- The 2-fibre product pseudofunctor is a prestack for the fppf topology.
  haveI : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack
      AlgebraicGeometry.Scheme.fppfTopology := by
    haveI := S.X.isStack
    haveI := (schemeStack U).isStack
    haveI := W.W.toStack.isStack
    exact TauCeti.Stack.twoFiberProduct.isPrestack νproj.left p
  -- Glue the local isomorphisms to a global isomorphism.
  let h𝒰 : Z.OpenCover := {
    I₀ := Z
    X := fun z => (Uz z).toScheme
    f := fun z => (Uz z).ι
    mem₀ := by
      rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun z => ⟨z, by simpa using hUzMem z⟩, inferInstance⟩ }
  have hSieve : CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f ∈
      AlgebraicGeometry.Scheme.fppfTopology Z :=
    AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology Z h𝒰.mem_grothendieckTopology
  have hex : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z),
      CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f a →
        ∃ (z : Z) (h : T' ⟶ (Uz z).toScheme), h ≫ (Uz z).ι = a := by
    intro T' a ha
    obtain ⟨z, h, hh⟩ :=
      (CategoryTheory.Sieve.mem_ofArrows_iff h𝒰.X h𝒰.f a).1 ha
    exact ⟨(z : ↥Z), h, hh.symm⟩
  let zfac : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z),
      CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f a → Z :=
    fun a ha => (hex a ha).choose
  let hfac : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z)
      (ha : CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f a),
      T' ⟶ (Uz (zfac a ha)).toScheme :=
    fun a ha => (hex a ha).choose_spec.choose
  have hfacEq : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z)
      (ha : CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f a),
      hfac a ha ≫ (Uz (zfac a ha)).ι = a :=
    fun a ha => (hex a ha).choose_spec.choose_spec
  obtain ⟨φhom, hφhom⟩ := HodgeAtoms.Stack.exists_hom_of_prestack
    AlgebraicGeometry.Scheme.fppfTopology
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
    ((G (op Z)).obj (show ULift.{u + 1}
      (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
      from ⟨⟨x⟩⟩))
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
    (CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f) hSieve
    (fun {T'} a ha => (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).hom) (by
      intro T' T'' a b ha
      show @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).hom T'' b (b ≫ a) (b ≫ a)
          rfl rfl =
        (ψiso (b ≫ a) (zfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfacEq (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))).hom
      rw [hψpull a (zfac a ha) (hfac a ha) (hfacEq a ha) b]
      exact hψindep (b ≫ a) (zfac a ha)
        (zfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
        (b ≫ hfac a ha)
        (hfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
        (by rw [CategoryTheory.Category.assoc, hfacEq a ha])
        (hfacEq (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b)))
  obtain ⟨φinv, hφinv⟩ := HodgeAtoms.Stack.exists_hom_of_prestack
    AlgebraicGeometry.Scheme.fppfTopology
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
    ((G (op Z)).obj (show ULift.{u + 1}
      (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
      from ⟨⟨x⟩⟩))
    (CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f) hSieve
    (fun {T'} a ha => (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).inv) (by
      intro T' T'' a b ha
      show @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).inv T'' b (b ≫ a) (b ≫ a)
          rfl rfl =
        (ψiso (b ≫ a) (zfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfacEq (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))).inv
      have key : ∀ {T' S : Scheme.{u}} {M₁ M₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op S⟩}
          {f : T' ⟶ S} (I : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).obj M₁ ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).obj M₂)
          {T'' : Scheme.{u}} (b : T'' ⟶ T') (c₁ c₂ : T'' ⟶ S)
          (hc₁ : b ≫ f = c₁) (hc₂ : b ≫ f = c₂),
          @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
              (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₁ M₂ T' f f I.hom T'' b c₁ c₂ hc₁ hc₂ ≫
            @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
              (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₂ M₁ T' f f I.inv T'' b c₂ c₁ hc₂ hc₁ = 𝟙 _ := by
        intro T' S M₁ M₂ f I T'' b c₁ c₂ hc₁ hc₂
        calc @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
                (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₁ M₂ T' f f I.hom T'' b c₁ c₂ hc₁ hc₂ ≫
              @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
                (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₂ M₁ T' f f I.inv T'' b c₂ c₁ hc₂ hc₁
            = @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
                (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₁ M₁ T' f f (I.hom ≫ I.inv) T'' b c₁ c₁ hc₁ hc₁ :=
              (Pseudofunctor.pullHom_comp _ _ _ _ _ _).symm
          _ = @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
                (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₁ M₁ T' f f (𝟙 _) T'' b c₁ c₁ hc₁ hc₁ :=
              congrArg (fun θ => @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
                (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) S S M₁ M₁ T' f f θ T'' b c₁ c₁ hc₁ hc₁)
                (CategoryTheory.Iso.hom_inv_id I)
          _ = 𝟙 _ := by
              simp [CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
      have h1 : @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
            (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
            ((G (op Z)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
              from ⟨⟨x⟩⟩))
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
            T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).hom T'' b (b ≫ a) (b ≫ a)
            rfl rfl ≫
          @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
            (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
            ((G (op Z)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
              from ⟨⟨x⟩⟩))
            T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).inv T'' b (b ≫ a) (b ≫ a)
            rfl rfl =
          𝟙 _ := by
        exact key (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)) b (b ≫ a) (b ≫ a) rfl rfl
      haveI : IsIso (@CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).hom T'' b (b ≫ a) (b ≫ a)
          rfl rfl) :=
        @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.isIso_pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a (zfac a ha) (hfac a ha) (hfacEq a ha)).hom
          (CategoryTheory.Iso.isIso_hom _) T'' b (b ≫ a) (b ≫ a) rfl rfl
      rw [hψpull a (zfac a ha) (hfac a ha) (hfacEq a ha) b,
        hψindep (b ≫ a) (zfac a ha)
          (zfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (b ≫ hfac a ha)
          (hfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (by rw [CategoryTheory.Category.assoc, hfacEq a ha])
          (hfacEq (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))] at h1
      exact (@CategoryTheory.IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ (CategoryTheory.Iso.isIso_hom _) _ h1).symm.trans
        (CategoryTheory.IsIso.Iso.inv_hom (ψiso (b ≫ a)
          (zfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfac (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))
          (hfacEq (b ≫ a) ((CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f).downward_closed ha b))))
      )
  have hφhomInv : φhom ≫ φinv = 𝟙 _ :=
    HodgeAtoms.Stack.hom_ext_of_prestack AlgebraicGeometry.Scheme.fppfTopology
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
      (CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f) hSieve (m := φhom ≫ φinv) (m' := 𝟙 _) (by
        intro T' a ha
        calc ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
              a.op.toLoc).toFunctor.map (φhom ≫ φinv)
            = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map φhom ≫
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map φinv :=
              CategoryTheory.Functor.map_comp _ _ _
          _ = 𝟙 _ := by
              rw [hφhom a ha, hφinv a ha]
              exact CategoryTheory.Iso.hom_inv_id _
          _ = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map (𝟙 _) :=
              (CategoryTheory.Functor.map_id _ _).symm)
  have hφinvHom : φinv ≫ φhom = 𝟙 _ :=
    HodgeAtoms.Stack.hom_ext_of_prestack AlgebraicGeometry.Scheme.fppfTopology
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
      (CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f) hSieve (m := φinv ≫ φhom) (m' := 𝟙 _) (by
        intro T' a ha
        calc ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
              a.op.toLoc).toFunctor.map (φinv ≫ φhom)
            = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map φinv ≫
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map φhom :=
              CategoryTheory.Functor.map_comp _ _ _
          _ = 𝟙 _ := by
              rw [hφinv a ha, hφhom a ha]
              exact CategoryTheory.Iso.inv_hom_id _
          _ = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
                a.op.toLoc).toFunctor.map (𝟙 _) :=
              (CategoryTheory.Functor.map_id _ _).symm)
  let φiso : (G (op Z)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
        from ⟨⟨x⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y :=
    ⟨φhom, φinv, hφhomInv, hφinvHom⟩
  have hφiso_hom : φiso.hom = φhom := rfl
  have hφpull : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).map φiso.hom =
        (ψiso a z h hh).hom := by
    intro T' a z h hh
    have ha : CategoryTheory.Sieve.ofArrows h𝒰.X h𝒰.f a :=
      (CategoryTheory.Sieve.mem_ofArrows_iff h𝒰.X h𝒰.f a).2 ⟨z, h, hh.symm⟩
    rw [hφiso_hom]
    exact (hφhom a ha).trans (hψindep a _ z _ h _ hh)
  exact ⟨φiso, hφpull⟩

private theorem glueAffineCompatX
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (Uz : ∀ z : Z, Z.Opens)
    (xz : ∀ z : Z, (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (xzIso : ∀ z : Z, (G (op (Uz z).toScheme)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj
          (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (Uz z).toScheme))) from ⟨⟨xz z⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op).obj y)
    (x : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (hx : ∀ z : Z, (Uz z).ι ≫ x = xz z)
    (Tiso : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (t ≫ s).op).obj y)
    (hAdapt : ∀ {Wtest : Scheme.{u}} (f g : Wtest ⟶ Z) (t : Wtest),
      ∃ V : Wtest.Opens, AlgebraicGeometry.IsAffineOpen V ∧ t ∈ V ∧
        (∃ (z : Z) (r : V.toScheme ⟶ (Uz z).toScheme), r ≫ (Uz z).ι = V.ι ≫ f) ∧
        (∃ (z' : Z) (r' : V.toScheme ⟶ (Uz z').toScheme), r' ≫ (Uz z').ι = V.ι ≫ g))
    (hAffUniq : ∀ {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z)
        (x₁ x₂ : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (φ₁ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₁⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)
        (φ₂ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₂⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y),
      ∃ hx : x₁ = x₂,
        eqToHom (congrArg (fun t : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨t⟩⟩)) hx) ≫ φ₂.hom = φ₁.hom) :
    ∀ {Wtest : Scheme.{u}} (f g : Wtest ⟶ Z), f ≫ q = g ≫ q → f ≫ x = g ≫ x := by
  intro Wtest f g hfgq
  choose V hVaff hVmem hVfacF hVfacG using fun t => hAdapt f g t
  let h𝒰W : Wtest.OpenCover := {
    I₀ := Wtest
    X := fun t => (V t).toScheme
    f := fun t => (V t).ι
    mem₀ := by
      rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun t => ⟨t, by simpa using hVmem t⟩, inferInstance⟩ }
  refine AlgebraicGeometry.Scheme.Cover.hom_ext h𝒰W (f ≫ x) (g ≫ x) ?_
  intro t
  haveI : AlgebraicGeometry.IsAffine (V t).toScheme := hVaff t
  obtain ⟨z, r, hr⟩ := hVfacF t
  obtain ⟨z', r', hr'⟩ := hVfacG t
  have hm1 : (V t).ι ≫ (f ≫ x) = r ≫ xz z := by
    rw [← CategoryTheory.Category.assoc, ← hr, CategoryTheory.Category.assoc, hx z]
  have hm2 : (V t).ι ≫ (g ≫ x) = r' ≫ xz z' := by
    rw [← CategoryTheory.Category.assoc, ← hr', CategoryTheory.Category.assoc, hx z']
  have ht1 : r ≫ ((Uz z).ι ≫ q) = ((V t).ι ≫ f) ≫ q := by
    rw [← CategoryTheory.Category.assoc, hr]
  have ht2 : r' ≫ ((Uz z').ι ≫ q) = ((V t).ι ≫ f) ≫ q := by
    rw [← CategoryTheory.Category.assoc, hr', CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, hfgq]
  have φ1 : (G (op (V t).toScheme)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op (V t).toScheme))) from ⟨⟨(V t).ι ≫ (f ≫ x)⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        (((V t).ι ≫ f) ≫ q).op).obj y :=
    eqToIso (congrArg (fun v : (V t).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op (V t).toScheme)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op (V t).toScheme))) from ⟨⟨v⟩⟩)) hm1) ≪≫
    Tiso r ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
    eqToIso (congrArg (fun v : (V t).toScheme ⟶ T =>
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y) ht1)
  have φ2 : (G (op (V t).toScheme)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op (V t).toScheme))) from ⟨⟨(V t).ι ≫ (g ≫ x)⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        (((V t).ι ≫ f) ≫ q).op).obj y :=
    eqToIso (congrArg (fun v : (V t).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op (V t).toScheme)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op (V t).toScheme))) from ⟨⟨v⟩⟩)) hm2) ≪≫
    Tiso r' ((Uz z').ι ≫ q) (xz z') (xzIso z') ≪≫
    eqToIso (congrArg (fun v : (V t).toScheme ⟶ T =>
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y) ht2)
  exact (hAffUniq ((V t).ι ≫ f) _ _ φ1 φ2).choose

/-- Gluing affine lifts to the atlas-lifted essential surjectivity: given, for every
affine scheme mapping to `Z`, a morphism to the normalization scheme with an isomorphism as
in the affine existence case, and uniqueness of such morphisms and isomorphisms over affine
schemes, the affine lifts agree on overlaps (checked over affine opens of the overlaps), so
they glue to a morphism over `Z` with an isomorphism over `Z`; compatibility along `q` is
checked over affine opens of the test scheme, where affine uniqueness applies. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_glue_affine"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_glue_affine
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      (W.W.toStackOver X).str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (hFsnd : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U))
            ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans
              ((F T).obj (Discrete.mk v)).property).symm)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
              ((eIso.hom.app (op T) v) ≫
                Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
                  (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)))
    (hFnat : ∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k)))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (hGsnd : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
        (((G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).snd) =
          x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)
    (hGnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'), Nonempty
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map u.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p u))
    (hGobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj
          (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))))

    (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (s : Z ⟶ A.U)
    (hs : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        q.op).obj y).fst ≅
      (A.map.app (.mk (op Z))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨s⟩⟩)))
    (hAffEx : ∀ {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z),
      ∃ x : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
        Nonempty ((G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x⟩⟩) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y))
    (hAffUniq : ∀ {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z)
        (x₁ x₂ : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (φ₁ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₁⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)
        (φ₂ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₂⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y),
      ∃ hx : x₁ = x₂,
        eqToHom (congrArg (fun t : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨t⟩⟩)) hx) ≫ φ₂.hom = φ₁.hom) :
    ∃ x : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      ∃ φ : (G (op Z)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Z))) from ⟨⟨x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y,
      (∀ {W : Scheme.{u}} (f g : W ⟶ Z), f ≫ q = g ≫ q → f ≫ x = g ≫ x) ∧
      (∀ {W : Scheme.{u}} (f g : W ⟶ Z) (hfgq : f ≫ q = g ≫ q) (hfgm : f ≫ x = g ≫ x),
        (eqToIso (hGobj (op W) (f ≫ x)) ≪≫
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op f.op
            (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from f ≫ x).op rfl).app
            (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).mapIso
            (eqToIso (hGobj (op Z) x).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op f.op
            (f ≫ q).op rfl).app y).inv =
        eqToHom (congrArg (fun t : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
              from ⟨⟨t⟩⟩)) hfgm) ≫
          (eqToIso (hGobj (op W) (g ≫ x)) ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op g.op
              (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from g ≫ x).op rfl).app
              (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).mapIso
              (eqToIso (hGobj (op Z) x).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op g.op
            (g ≫ q).op rfl).app y).inv ≫
          eqToHom (congrArg (fun t : W ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj y)
            hfgq).symm) := by
  -- The universal object over the normalization scheme, and `hGobj` rewritten with it.
  have hGobj' : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) :=
    hGobj
  -- Affine open neighbourhoods of points of `Z`, and chosen affine lifts over them.
  have hUz : ∀ z : Z, ∃ Vz : Z.Opens, AlgebraicGeometry.IsAffineOpen Vz ∧ z ∈ Vz := by
    intro z
    obtain ⟨W, hW, hz, -⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := ⊤) (by simp)
    exact ⟨W, hW, hz⟩
  choose Uz hUzAff hUzMem using hUz
  have hLift : ∀ z : Z, ∃ xz : (Uz z).toScheme ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      Nonempty ((G (op (Uz z).toScheme)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj
            (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (Uz z).toScheme))) from ⟨⟨xz⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          ((Uz z).ι ≫ q).op).obj y) := by
    intro z
    haveI : AlgebraicGeometry.IsAffine (Uz z).toScheme := hUzAff z
    exact hAffEx (Uz z).ι
  choose xz hxzIso using hLift
  have xzIso : ∀ z : Z, (G (op (Uz z).toScheme)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj
          (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (Uz z).toScheme))) from ⟨⟨xz z⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        ((Uz z).ι ≫ q).op).obj y := fun z => (hxzIso z).some
  -- The canonical identification of `G` along a morphism, from `hGobj`.
  let C : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj
          ((G (op S2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
            from ⟨⟨m⟩⟩)) :=
    fun t m => eqToIso (hGobj' (op _) (t ≫ m)) ≪≫
      (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        (show _ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
        (show _ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app
        (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso
        (eqToIso (hGobj' (op _) m).symm)
  have hC : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      C t m = eqToIso (hGobj' (op S1) (t ≫ m)) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (show S2 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
          (show S1 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app
          (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso
          (eqToIso (hGobj' (op S2) m).symm) :=
    fun t m => rfl
  -- Transport of an isomorphism to the pullback of `y` along a composite, via `C`.
  let Tiso : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (t ≫ s).op).obj y :=
    fun t s m φ => C t m ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso φ ≪≫
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        s.op t.op (t ≫ s).op rfl).app y).symm
  have hT : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2) (s : S2 ⟶ T)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op S2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      Tiso t s m φ = C t m ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso φ ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op t.op (t ≫ s).op rfl).app y).symm :=
    fun t s m φ => rfl
  -- Changing the chosen composite in a composition comparison only conjugates by `eqToHom`.
  have hmcFg : ∀ {A1 A2 A3 : Scheme.{u}} (a : A2 ⟶ A3) (b : A1 ⟶ A2) {fg1 fg2 : A1 ⟶ A3}
      (h1 : a.op ≫ b.op = fg1.op) (h2 : a.op ≫ b.op = fg2.op) (hfg : fg1 = fg2)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩),
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a.op b.op fg2.op h2).app w) =
        eqToIso (congrArg (fun v : A1 ⟶ A3 =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w) hfg).symm ≪≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            a.op b.op fg1.op h1).app w) := by
    intro A1 A2 A3 a b fg1 fg2 h1 h2 hfg w
    subst hfg
    simp
  -- Pentagon for the composition comparisons of the 2-fibre product (scheme form).
  have hPent : ∀ {R1 R2 R3 Tt : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3) (s : R3 ⟶ Tt)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op Tt⟩),
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op (r ≫ t).op ((r ≫ t) ≫ s).op rfl).app w).hom ≫
        (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj w)).hom) =
      eqToHom (congrArg (fun v : R1 ⟶ Tt =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w)
        (CategoryTheory.Category.assoc r t s)) ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (t ≫ s).op r.op (r ≫ (t ≫ s)).op rfl).app w).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
          (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            s.op t.op (t ≫ s).op rfl).app w).hom) := by
    intro R1 R2 R3 Tt r t s w
    have hchild : ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (t ≫ s).op r.op ((r ≫ t) ≫ s).op
            ((CategoryTheory.op_comp (f := r) (g := t ≫ s)).symm.trans
              (congrArg Opposite.op (CategoryTheory.Category.assoc r t s).symm))).app w).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map
          (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            s.op t.op (t ≫ s).op rfl).app w).hom) =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          s.op (r ≫ t).op ((r ≫ t) ≫ s).op rfl).app w).hom ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj w)).hom :=
      HodgeAtoms.Stack.twoFiberProduct_mapCompIso_assoc νproj.left p
        s.op t.op r.op (t ≫ s).op (r ≫ t).op ((r ≫ t) ≫ s).op rfl rfl
        ((CategoryTheory.op_comp (f := r) (g := t ≫ s)).symm.trans
          (congrArg Opposite.op (CategoryTheory.Category.assoc r t s).symm)) rfl w
    have h := hmcFg (t ≫ s) r rfl
      ((CategoryTheory.op_comp (f := r) (g := t ≫ s)).symm.trans
        (congrArg Opposite.op (CategoryTheory.Category.assoc r t s).symm)) (CategoryTheory.Category.assoc r t s).symm w
    rw [← hchild, h]
    simp
  -- Naturality of the composition comparisons.
  have hmcNat : ∀ {A1 A2 A3 : Scheme.{u}} (a : A2 ⟶ A3) (b : A1 ⟶ A2) {fg : A1 ⟶ A3}
      (hfg : a.op ≫ b.op = fg.op)
      {w1 w2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩}
      (θ : w1 ≅ w2),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p fg.op).mapIso θ ≪≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            a.op b.op fg.op hfg).app w2) =
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a.op b.op fg.op hfg).app w1) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op) ⋙
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p b.op)).mapIso θ := by
    intro A1 A2 A3 a b fg hfg w1 w2 θ
    apply CategoryTheory.Iso.ext
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.comp_map]
    exact (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
      a.op b.op fg.op hfg).hom.naturality θ.hom
  --`mapComp'` of the 2-fibre product is its `mapCompIso`.
  have hmc : ∀ {Y₀ Y₁ Y₂ : Scheme.{u}ᵒᵖ} (a : Y₀ ⟶ Y₁) (b : Y₁ ⟶ Y₂) (ab : Y₀ ⟶ Y₂)
      (hab : a ≫ b = ab) (x : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} νproj.left p Y₀),
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).mapComp' a.toLoc b.toLoc
        ab.toLoc (congrArg Quiver.Hom.toLoc hab)).hom.toNatTrans.app x) =
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a b ab hab).app x).hom := by
    intro Y₀ Y₁ Y₂ a b ab hab x
    subst hab
    change (((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).mapComp' a.toLoc
        b.toLoc _ rfl).hom.toNatTrans.app x) =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        a b (a ≫ b) rfl).app x).hom
    rw [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · rw [← CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst _ _ a.toLoc b.toLoc
          (a.toLoc ≫ b.toLoc) rfl x]
      show _ = (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        a b (a ≫ b) rfl).hom.app x).fst)
      rw [TauCeti.Stack.twoFiberProduct.mapCompIso_hom_app_fst _ _ a b (a ≫ b) rfl x]
      rfl
    · rw [← CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd _ _ a.toLoc b.toLoc
          (a.toLoc ≫ b.toLoc) rfl x]
      show _ = (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        a b (a ≫ b) rfl).hom.app x).snd)
      rw [TauCeti.Stack.twoFiberProduct.mapCompIso_hom_app_snd _ _ a b (a ≫ b) rfl x]
      rfl
  -- `mapCompIsoApp` of the 2-fibre product is its `mapCompIso`.
  have hmcApp : ∀ {A1 A2 A3 : Scheme.{u}} (a1 : A2 ⟶ A3) (b1 : A1 ⟶ A2) {c1 : A1 ⟶ A3}
      (hc : b1 ≫ a1 = c1)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩),
      (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)) a1 b1 c1 hc w =
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a1.op b1.op c1.op (congrArg Opposite.op hc)).app w := by
    intro A1 A2 A3 a1 b1 c1 hc w
    apply CategoryTheory.Iso.ext
    show (((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).mapComp' a1.op.toLoc
        b1.op.toLoc c1.op.toLoc
        (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hc))).hom.toNatTrans.app w) = _
    rw [hmc a1.op b1.op c1.op (congrArg Opposite.op hc) w]
  -- Transport of a composition comparison along an equality of the first morphism.
  have hmcTransport : ∀ {A1 A2 A3 : Scheme.{u}} {a1 a1' : A2 ⟶ A3} (h : a1 = a1')
      (b1 : A1 ⟶ A2) {fg fg' : A1 ⟶ A3}
      (hfg : a1.op ≫ b1.op = fg.op) (hfg' : a1'.op ≫ b1.op = fg'.op) (hfg2 : fg = fg')
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op A3⟩),
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          a1.op b1.op fg.op hfg).app w) =
        eqToIso (congrArg (fun v : A1 ⟶ A3 =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w) hfg2) ≪≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            a1'.op b1.op fg'.op hfg').app w) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p b1.op).mapIso
            (eqToIso (congrArg (fun v : A2 ⟶ A3 =>
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj w) h)).symm := by
    intro A1 A2 A3 a1 a1' h b1 fg fg' hfg hfg' hfg2 w
    subst h
    subst hfg2
    apply CategoryTheory.Iso.ext
    show ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        a1.op b1.op fg.op hfg).app w).hom =
      𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        a1.op b1.op fg.op hfg').app w).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p b1.op).map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id] <;>
      exact (CategoryTheory.Category.comp_id _).symm
  -- Coherence of the canonical identification `C`.
  have hCcoh : ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3)
      (m : R3 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) ≪≫ C r (t ≫ m) ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso (C t m) =
      C (r ≫ t) m ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
          ((G (op R3)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R3)))
            from ⟨⟨m⟩⟩)) := by
    exact normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_c K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' C hC
  -- Coherence of transport: transporting twice is transporting along the composite.
  have hTcoh : ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3) (s : R3 ⟶ T)
      (m : R3 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op R3)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R3)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) ≪≫
        Tiso r (t ≫ s) (t ≫ m) (Tiso t s m φ) =
      Tiso (r ≫ t) s m φ ≪≫
        eqToIso (congrArg (fun v : R1 ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc r t s)) := by
    exact normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_t K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' y C hC Tiso hT hCcoh
  -- `C` respects equality of the morphism to the normalization.
  have hCresp : ∀ {R1 R2 : Scheme.{u}} (r : R1 ⟶ R2)
      {m1 m2 : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin} (h : m1 = m2),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (congrArg (fun v => r ≫ v) h)) ≪≫ C r m2 =
      C r m1 ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso
        (eqToIso (congrArg (fun v : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R2)))
            from ⟨⟨v⟩⟩)) h)) := by
    intro R1 R2 r m1 m2 h
    subst h
    apply CategoryTheory.Iso.ext
    show 𝟙 _ ≫ (C r m1).hom =
      (C r m1).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (𝟙 _)
    exact (CategoryTheory.Category.id_comp _).trans
      ((CategoryTheory.Category.comp_id _).symm.trans
        (congrArg (fun θ => (C r m1).hom ≫ θ) (CategoryTheory.Functor.map_id _ _)).symm)
  -- Transport respects equality of the transporting morphism.
  have hTtransport : ∀ {R1 R2 : Scheme.{u}} {t1 t2 : R1 ⟶ R2} (h : t1 = t2)
      (s : R2 ⟶ T) (m : R2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G (op R2)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R2)))
          from ⟨⟨m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p s.op).obj y),
      Tiso t1 s m φ =
        eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op R1)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
              from ⟨⟨v⟩⟩)) (show t1 ≫ m = t2 ≫ m by rw [h])) ≪≫ Tiso t2 s m φ ≪≫
          eqToIso (congrArg (fun v : R1 ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
            (show t2 ≫ s = t1 ≫ s by rw [h])) := by
    intro R1 R2 t1 t2 h s m φ
    subst h
    apply CategoryTheory.Iso.ext
    show (Tiso t1 s m φ).hom = 𝟙 _ ≫ (Tiso t1 s m φ).hom ≫ 𝟙 _
    exact ((CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _)).symm
  -- Affine neighbourhoods mapping into the chosen affine opens, for two morphisms at once.
  have hAdapt : ∀ {Wtest : Scheme.{u}} (f g : Wtest ⟶ Z) (t : Wtest),
      ∃ V : Wtest.Opens, AlgebraicGeometry.IsAffineOpen V ∧ t ∈ V ∧
        (∃ (z : Z) (r : V.toScheme ⟶ (Uz z).toScheme), r ≫ (Uz z).ι = V.ι ≫ f) ∧
        (∃ (z' : Z) (r' : V.toScheme ⟶ (Uz z').toScheme), r' ≫ (Uz z').ι = V.ι ≫ g) := by
    intro Wtest f g t
    obtain ⟨V, hVaff, htV, hVsub⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
        (U := (TopologicalSpace.Opens.map f.base).obj (Uz (f t)) ⊓
          (TopologicalSpace.Opens.map g.base).obj (Uz (g t))) (by
          exact ⟨hUzMem (f t), hUzMem (g t)⟩)
    refine ⟨V, hVaff, htV, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := (Stacks.AlgebraicGeometry.exists_factorsThrough_iff_range_subset
        (Uz (f t)) (V.ι ≫ f)).2 (by
          rintro _ ⟨v, rfl⟩
          have hv := hVsub v.2
          simp only [TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_map,
            Scheme.Hom.comp_base] at hv
          exact hv.1)
      exact ⟨f t, r, hr⟩
    · obtain ⟨r', hr'⟩ := (Stacks.AlgebraicGeometry.exists_factorsThrough_iff_range_subset
        (Uz (g t)) (V.ι ≫ g)).2 (by
          rintro _ ⟨v, rfl⟩
          have hv := hVsub v.2
          simp only [TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_map,
            Scheme.Hom.comp_base] at hv
          exact hv.2)
      exact ⟨g t, r', hr'⟩
  -- Glue the chosen affine lifts to a morphism `x : Z ⟶ U^nu`.
  obtain ⟨x, hx⟩ : ∃ x : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      ∀ z : Z, (Uz z).ι ≫ x = xz z := by
    refine Stacks.AlgebraicGeometry.Scheme.exists_hom_of_affine_compat Uz hUzMem xz ?_
    intro z z' Rr instR r r' hr
    haveI := instR
    have φ1 : (G (op Rr)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Rr)))
          from ⟨⟨r ≫ xz z⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          ((r ≫ (Uz z).ι) ≫ q).op).obj y :=
      Tiso r ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
        eqToIso (congrArg (fun v : Rr ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc r (Uz z).ι q)).symm
    have φ2 : (G (op Rr)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Rr)))
          from ⟨⟨r' ≫ xz z'⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          ((r ≫ (Uz z).ι) ≫ q).op).obj y :=
      Tiso r' ((Uz z').ι ≫ q) (xz z') (xzIso z') ≪≫
        eqToIso (congrArg (fun v : Rr ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (CategoryTheory.Category.assoc r' (Uz z').ι q)).symm ≪≫
        eqToIso (congrArg (fun v : Rr ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (congrArg (fun v => v ≫ q) hr)).symm
    exact (hAffUniq (r ≫ (Uz z).ι) (r ≫ xz z) (r' ≫ xz z') φ1 φ2).choose
  -- The local isomorphism over a morphism factoring through a chosen affine open.
  let ψiso : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p a.op).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y) :=
    fun a z h hh => (C a x).symm ≪≫
      eqToIso (congrArg (fun v : _ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op _)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op _)))
          from ⟨⟨v⟩⟩)) (show a ≫ x = h ≫ xz z by rw [← hh, CategoryTheory.Category.assoc, hx z])) ≪≫
      Tiso h ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
      eqToIso (congrArg (fun v : _ ⟶ T =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
        (show h ≫ ((Uz z).ι ≫ q) = a ≫ q by rw [← CategoryTheory.Category.assoc, hh])) ≪≫
      (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
        q.op a.op (a ≫ q).op rfl).app y
  have hψ : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a),
      ψiso a z h hh = (C a x).symm ≪≫
        eqToIso (congrArg (fun v : T' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op T')).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T')))
            from ⟨⟨v⟩⟩)) (show a ≫ x = h ≫ xz z by rw [← hh, CategoryTheory.Category.assoc, hx z])) ≪≫
        Tiso h ((Uz z).ι ≫ q) (xz z) (xzIso z) ≪≫
        eqToIso (congrArg (fun v : T' ⟶ T =>
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p v.op).obj y)
          (show h ≫ ((Uz z).ι ≫ q) = a ≫ q by rw [← CategoryTheory.Category.assoc, hh])) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          q.op a.op (a ≫ q).op rfl).app y :=
    fun a z h hh => rfl
  -- The 2-fibre product pseudofunctor is a prestack for the fppf topology.
  haveI : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack
      AlgebraicGeometry.Scheme.fppfTopology := by
    haveI := S.X.isStack
    haveI := (schemeStack U).isStack
    haveI := W.W.toStack.isStack
    exact TauCeti.Stack.twoFiberProduct.isPrestack νproj.left p
  -- Pulling a local isomorphism back along a further morphism.
  have hψpull : ∀ {T' T'' : Scheme.{u}} (a : T' ⟶ Z) (z : Z) (h : T' ⟶ (Uz z).toScheme)
      (hh : h ≫ (Uz z).ι = a) (b : T'' ⟶ T'),
      @CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom Scheme.{u} _
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Z Z
          ((G (op Z)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z)))
            from ⟨⟨x⟩⟩))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
          T' a a (ψiso a z h hh).hom T'' b (b ≫ a) (b ≫ a) rfl rfl =
        (ψiso (b ≫ a) z (b ≫ h) (by rw [CategoryTheory.Category.assoc, hh])).hom := by
    exact normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_pull K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' q y Uz hUzAff hUzMem xz xzIso x hx C hC Tiso hT ψiso hψ hCcoh hTcoh hPent hmcNat hmcTransport hmcApp
  -- The local isomorphism is independent of the factorisation, over any scheme.
  have hψindep : ∀ {T' : Scheme.{u}} (a : T' ⟶ Z) (z z' : Z) (h : T' ⟶ (Uz z).toScheme)
      (h' : T' ⟶ (Uz z').toScheme) (hh : h ≫ (Uz z).ι = a) (hh' : h' ≫ (Uz z').ι = a),
      (ψiso a z h hh).hom = (ψiso a z' h' hh').hom := by
    exact normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_indep K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' q y hAffUniq Uz hUzAff hUzMem xz xzIso x hx C hC Tiso hT ψiso hψ hψpull hAdapt
  obtain ⟨φiso, hφpull⟩ := glueAffineIso K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' q y Uz hUzAff hUzMem xz xzIso x hx C hC Tiso hT ψiso hψ hψpull hψindep
  refine ⟨x, φiso, ?_, ?_⟩
  · intro Wtest f g hfgq
    exact glueAffineCompatX K X W U p hUfin S νproj G q y Uz xz xzIso x hx Tiso hAdapt hAffUniq f g hfgq
  · intro Wtest f g hfgq hfgm
    exact normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_compat_phi K X W U p bU B hS hBU hUfin S νproj G (glueUniversalObj K X W U p bU B hS hBU hUfin S νproj V eIso pHom hpleft F) hGobj' q y hAffUniq Uz hUzAff hUzMem xz xzIso x hx C hC Tiso hT ψiso hψ φiso hφpull hψpull hψindep hCcoh hTcoh hCresp hTtransport hPent hmcNat f g hfgq hfgm

end HodgeAtoms.Stack.IntegralSubstack
