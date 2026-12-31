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
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import StacksFrontier.CategoryTheory.FibredOneMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Over a scheme belonging to the big site, the forward functor is full: the
fibre equivalence `F` at that site object is an equivalence from a discrete category,
and the object formula for `G` and naturality of `F` identify `G` there with `F`, so a
morphism between images at a site scheme comes from the unique identity of the discrete
category. This is the site-scheme case of full faithfulness of `G`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ff_bcase"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_bcase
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
 :
    ∀ Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
    (G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).Full := by
  classical
  subst p
  intro Z
  refine ⟨?_⟩
  intro X Y φ
  rcases X with ⟨⟨x⟩⟩
  rcases Y with ⟨⟨y⟩⟩
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  let SZ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Z
  let N := Stacks.AlgebraicGeometry.Space.normSpace B S hS (Stacks.AlgebraicGeometry.siteObject B S hS hBU bU) hUfin
  have eqN : B.inclusion.map N.hom = Stacks.AlgebraicGeometry.Scheme.normalization U hUfin ≫ bU :=
    Stacks.AlgebraicGeometry.Space.inclusion_hom_normSpace B S hS (Stacks.AlgebraicGeometry.siteObject B S hS hBU bU) hUfin
  -- A morphism in the 2-fibre product has discrete second component, so the two
  -- maps to `U` agree. They need not lie over the original structure map of `Z`.
  have hcomp : x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = y ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin := by
    have hsx := hGsnd (op SZ) x
    have hsy := hGsnd (op SZ) y
    have hsnd := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
      (P := yoneda.obj U) φ.snd
    exact hsx.symm.trans (hsnd.trans hsy)
  -- Retarget the same underlying scheme at the structure map of that common image.
  let Z' : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS Z.left.property ((x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) ≫ bU)
  have hZ'hom : B.inclusion.map Z'.hom = (x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) ≫ bU := rfl
  have hxcompat : (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from x) ≫
      B.inclusion.map N.hom = B.inclusion.map Z'.hom := by
    rw [eqN]
    exact (Category.assoc x (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) bU).symm.trans hZ'hom.symm
  have hycompat : (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from y) ≫
      B.inclusion.map N.hom = B.inclusion.map Z'.hom := by
    rw [eqN]
    exact (Category.assoc y (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) bU).symm.trans
      ((congrArg (fun f => f ≫ bU) hcomp.symm).trans hZ'hom.symm)
  obtain ⟨kx, hkx⟩ : ∃ k : Z' ⟶ N,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map k =
        (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from x) :=
    ⟨Stacks.AlgebraicGeometry.Space.siteHom B S hS _ hxcompat,
      Stacks.AlgebraicGeometry.Space.toScheme_map_siteHom B S hS _ hxcompat⟩
  obtain ⟨ky, hky⟩ : ∃ k : Z' ⟶ N,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map k =
        (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from y) :=
    ⟨Stacks.AlgebraicGeometry.Space.siteHom B S hS _ hycompat,
      Stacks.AlgebraicGeometry.Space.toScheme_map_siteHom B S hS _ hycompat⟩
  have _hFZ' := hF Z'
  set v0 : V.obj (op N) := eIso.inv.app (op N) (𝟙 N) with hv0def
  have hv0e : eIso.hom.app (op N) v0 = 𝟙 N := by
    simp [hv0def]
  have e_of : ∀ k : Z' ⟶ N, eIso.hom.app (op Z') (V.map k.op v0) = k := by
    intro k
    have hn := CategoryTheory.NatTrans.naturality_apply eIso.hom k.op v0
    rw [hv0e] at hn
    simpa using hn
  have ιx := (Classical.choice (hFnat kx)).app (Discrete.mk v0)
  have ιy := (Classical.choice (hFnat ky)).app (Discrete.mk v0)
  let 𝒳 := StackOver.twoFibreProduct νproj pHom
  let pfib := (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
  let q := StacksBridge.toBigFppfProj B S hS 𝒳
  let Tfun := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳
  have hT : Tfun ⋙ q = pfib :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
  have _ : pfib.IsFibered :=
    (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).property.isFibered
  let move (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) := Stacks.CategoryTheory.Functor.Fiber.mapOfComp pfib q Tfun hT W
  let AN := (F N).obj (Discrete.mk v0)
  let Ax := (F Z').obj (Discrete.mk (V.map kx.op v0))
  let Ay := (F Z').obj (Discrete.mk (V.map ky.op v0))
  let Lx := (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback kx).obj AN
  let Ly := (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback ky).obj AN
  let αx := Functor.IsPreFibered.pullbackMap AN.property kx
  let αy := Functor.IsPreFibered.pullbackMap AN.property ky
  have hαx : q.IsHomLift kx (Tfun.map αx) :=
    Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hT kx αx
  have hαy : q.IsHomLift ky (Tfun.map αy) :=
    Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hT ky αy
  let eU : SZ ≅ Z'.left.obj := Iso.refl _
  let eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N ≅ N.left.obj := Iso.refl _
  have hrx : eU.hom ≫ kx.left.hom =
      (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from x) ≫ eV.hom := by
    simp [eU, eV]
    rw [← hkx]
    rfl
  have hry : eU.hom ≫ ky.left.hom =
      (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from y) ≫ eV.hom := by
    simp [eU, eV]
    rw [← hky]
    rfl
  let Jx := StacksBridge.strictFiberPullbackIso B S hS 𝒳 Z' N SZ
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N) eU eV
    (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from x) kx hrx
    ((move N).obj AN) ((move Z').obj Lx) (Tfun.map αx) hαx
  let Jy := StacksBridge.strictFiberPullbackIso B S hS 𝒳 Z' N SZ
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N) eU eV
    (show SZ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N from y) ky hry
    ((move N).obj AN) ((move Z').obj Ly) (Tfun.map αy) hαy
  have normIso (A D : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (h : A = D)
      (z : 𝒳.X.toSchPseudofunctor.obj ⟨op A.left.obj⟩) :
      Nonempty (((𝒳.X.toSchPseudofunctor.map ((Iso.refl D.left.obj).hom ≫
        eqToHom (congrArg (fun L : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => L.left.obj)
          h.symm)).op.toLoc).toFunctor.obj z) ≅ cast (congrArg
            (fun L : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              (𝒳.X.toSchPseudofunctor.obj ⟨op L.left.obj⟩ : Type _)) h) z) := by
    subst D
    simp only [Iso.refl_hom, eqToHom_refl, Category.id_comp, op_id, cast_eq]
    exact ⟨(Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op A.left.obj)))).app z⟩
  let normalize (D : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (Y : pfib.Fiber D) :=
    Classical.choice (normIso ((move D).obj Y).val.base D
      ((StacksBridge.toBigFppfProj_obj B _ hS 𝒳 ((move D).obj Y).val).symm.trans
        ((move D).obj Y).property) ((move D).obj Y).val.fiber)
  let ρx := Jx ≪≫ ((𝒳.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.mapIso
    (normalize N AN)) ≪≫ (eqToIso (hGobj (op SZ) x)).symm
  let ρy := Jy ≪≫ ((𝒳.X.toSchPseudofunctor.map y.op.toLoc).toFunctor.mapIso
    (normalize N AN)) ≪≫ (eqToIso (hGobj (op SZ) y)).symm
  have hm : (move Z').Full := Stacks.CategoryTheory.Functor.Fiber.full_mapOfComp hT Z'
  let E := StacksBridge.strictFiberSchemeHomEquiv B S hS 𝒳 Z' SZ eU
    ((move Z').obj Lx) ((move Z').obj Ly)
  obtain ⟨g, _⟩ := (move Z').map_surjective (E.symm (asIso (ρx.hom ≫ φ ≫ ρy.inv)))
  have ιx' : Ax ≅ Lx := ιx
  have ιy' : Ay ≅ Ly := ιy
  obtain ⟨d, _⟩ := (F Z').map_surjective (ιx'.hom ≫ g ≫ ιy'.inv)
  have hv : V.map kx.op v0 = V.map ky.op v0 := Discrete.eq_of_hom d
  have hkxy : kx = ky := (e_of kx).symm.trans ((congrArg (eIso.hom.app (op Z')) hv).trans (e_of ky))
  have hxyeq : x = y := hkx.symm.trans ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map hkxy).trans hky)
  subst y
  refine ⟨𝟙 _, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  let E' := StacksBridge.strictFiberSchemeHomEquiv B S hS 𝒳 Z' SZ eU
    ((move Z').obj Lx) ((move Z').obj Lx)
  have unique (a b : Lx ⟶ Lx) : a = b := by
    obtain ⟨u, hu⟩ := (F Z').map_surjective (ιx'.hom ≫ a ≫ ιx'.inv)
    obtain ⟨v, hv⟩ := (F Z').map_surjective (ιx'.hom ≫ b ≫ ιx'.inv)
    apply (cancel_epi ιx'.hom).mp
    apply (cancel_mono ιx'.inv).mp
    rw [Category.assoc, Category.assoc, ← hu, ← hv, Subsingleton.elim u v]
  have allEq (a b : (move Z').obj Lx ⟶ (move Z').obj Lx) : a = b := by
    obtain ⟨u, rfl⟩ := (move Z').map_surjective a
    obtain ⟨v, rfl⟩ := (move Z').map_surjective b
    rw [unique u v]
  apply (cancel_epi ρx.hom).mp
  apply (cancel_mono ρx.inv).mp
  exact congrArg Iso.hom (E'.symm.injective (allEq (E'.symm (asIso ((ρx.hom ≫ 𝟙 _) ≫ ρx.inv))) (E'.symm (asIso ((ρx.hom ≫ φ) ≫ ρx.inv)))))

end HodgeAtoms.Stack.IntegralSubstack
