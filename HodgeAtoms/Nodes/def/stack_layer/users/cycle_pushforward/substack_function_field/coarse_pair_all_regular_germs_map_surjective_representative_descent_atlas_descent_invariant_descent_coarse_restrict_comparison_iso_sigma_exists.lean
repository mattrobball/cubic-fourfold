module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_restrict_sigma_setup_over_base
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.uniform_moduli_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_open_immersion_flat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_map_to_space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descent of the coarse map of the pulled-back stack to `A`: in the
coarse-pair setting of `coarseRestrict_comparisonIso`, the coarse map
`π' : X ×_M A ⟶ M'` descends along the second projection, i.e. there is a morphism
`σ : A ⟶ M'` of algebraic spaces whose composite with the second projection is
isomorphic to `π'` by an invertible modification. On a local coarse presentation
of `X` the categorical quotient commutes with the flat (open) base change `k`, so
`π'` is invariant under the presentation groupoid pulled back to `A` and descends
to `A`; the local maps glue by uniqueness. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.comparison_iso.sigma_exists"]
theorem coarseRestrict_comparisonIso_sigmaExists
{B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom)
    (M' : AlgSpace.{u})
    (π' : StackInGroupoids.Hom
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      (ofAlgSpace M'))
    (hπ'init : ∀ (C : AlgSpace.{u})
      (g : StackInGroupoids.Hom
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        (ofAlgSpace C)),
      ∃! φ : M' ⟶ C, Nonempty (Pseudofunctor.StrongTrans.Modification
        (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) g))
    (hπ'geo : IsGeometricPointBijection
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      M' π')
    (hsndgeo : IsGeometricPointBijection
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      A
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))) :
    ∃ σ : A ⟶ M', Nonempty (Pseudofunctor.StrongTrans.Modification
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))).vcomp
        (HodgeAtoms.Stack.ofPresheafHom σ.hom)) π') := by
  classical
  -- Over-`B` setup.
  obtain ⟨q, πOver, kOver, q', π'Over, hπOverLeft, hkOverLeft, hπ'HEq⟩ :=
    coarseRestrict_sigmaExists_setup_overBase hDM hSep hFT π hπ k hk M' π' hπ'init
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  -- Algebraic data for the stacks and spaces named in `B`.
  have hXalg : IsAlgebraicStack X.X := hDM.isAlgebraicStack
  have hMalg : IsAlgebraicStack (ofAlgSpace M) :=
    (algebraicSpace_isDeligneMumford M).isAlgebraicStack
  have hAalg : IsAlgebraicStack (ofAlgSpace A) :=
    (algebraicSpace_isDeligneMumford A).isAlgebraicStack
  have hPalg : IsAlgebraicStack (StackOver.twoFibreProduct πOver kOver).X :=
    twoFibreProduct_isAlgebraicStack πOver.left kOver.left hXalg hMalg hAalg
  obtain ⟨Ax⟩ := hXalg.nonempty_smoothAtlas
  obtain ⟨Rx, -⟩ := Ax.isSmooth.2.2 Ax.U Ax.map
  obtain ⟨URx, aRx, haRx⟩ := Rx.isAlgebraicSpace.exists_etaleAtlas
  let πRx : EtalePresentation Rx.space := ⟨URx, aRx, haRx⟩
  obtain ⟨Ap⟩ := hPalg.nonempty_smoothAtlas
  obtain ⟨Rp, -⟩ := Ap.isSmooth.2.2 Ap.U Ap.map
  obtain ⟨URp, aRp, haRp⟩ := Rp.isAlgebraicSpace.exists_etaleAtlas
  let πRp : EtalePresentation Rp.space := ⟨URp, aRp, haRp⟩
  obtain ⟨UM, aM, haM⟩ := M.property.exists_etaleAtlas
  let πM : EtalePresentation M.obj := ⟨UM, aM, haM⟩
  obtain ⟨UA, aA, haA⟩ := A.property.exists_etaleAtlas
  let πA : EtalePresentation A.obj := ⟨UA, aA, haA⟩
  obtain ⟨UM', aM', haM'⟩ := M'.property.exists_etaleAtlas
  let πM' : EtalePresentation M'.obj := ⟨UM', aM', haM'⟩
  -- One big site containing every scheme above.
  obtain ⟨Site, hSite⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({B, Ax.U, URx, UM, UA, UM', Ap.U, URp} : Set Scheme.{u})
  have hB0 : Site.Contains B := hSite B (by simp)
  have hAxU : Site.Contains Ax.U := hSite Ax.U (by simp)
  have hπRxU : Site.Contains πRx.U := hSite URx (by simp)
  have hπMU : Site.Contains πM.U := hSite UM (by simp)
  have hπAU : Site.Contains πA.U := hSite UA (by simp)
  have hπM'U : Site.Contains πM'.U := hSite UM' (by simp)
  have hApU : Site.Contains Ap.U := hSite Ap.U (by simp)
  have hπRpU : Site.Contains πRp.U := hSite URp (by simp)
  have hAX : ∃ (A₀ : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A₀.map A₀.map)
      (π₀ : EtalePresentation R.space), Site.Contains A₀.U ∧ Site.Contains π₀.U :=
    ⟨Ax, Rx, πRx, hAxU, hπRxU⟩
  have hAP : ∃ (A₀ : SmoothAtlas (StackOver.twoFibreProduct πOver kOver).X.toSchPseudofunctor)
      (R : SpaceRep A₀.map A₀.map) (π₀ : EtalePresentation R.space),
      Site.Contains A₀.U ∧ Site.Contains π₀.U :=
    ⟨Ap, Rp, πRp, hApU, hπRpU⟩
  -- The square over the restricted `k`.
  have hkS : k.hom ≫ q.hom = (k ≫ q).hom := rfl
  obtain ⟨f, eAmap, isoQ, hf, hfst, ⟨hP⟩⟩ :=
    StacksBridge.exists_isTwoFibreProduct_restriction Site hB0 X (Over.mk q)
      (Over.mk (k ≫ q)) πOver k hkS kOver hkOverLeft
  -- Uniformity of the restricted coarse map, based changed along `k`.
  have hp : coarseModuliSpaceDMStack X hDM hSep hFT (Over.mk q).left πOver.left := by
    rw [hπOverLeft]
    exact hπ
  obtain ⟨f_lib, -, hunif⟩ :=
    StacksBridge.isUniformModuliSpace_of_coarseModuliSpaceDMStack.{u, u} Site hB0 X
      ⟨hDM, hSep, hFT⟩ hXalg hAX (Over.mk q) πM hπMU πOver hp f hf
  let PA : Stacks.AlgebraicGeometry.AlgebraicSpaces Site B hB0 :=
    ⟨(StacksBridge.spaceRestriction Site B hB0 A.obj (k ≫ q).hom).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 A.obj A.property
        (k ≫ q).hom πA hπAU⟩
  let aSpace : PA ⟶ ⟨(StacksBridge.spaceRestriction Site B hB0 M.obj q.hom).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 M.obj M.property
        q.hom πM hπMU⟩ :=
    ObjectProperty.homMk (StacksBridge.spaceRestrictionMap k.hom hkS)
  have hflat : Stacks.AlgebraicGeometry.Space.IsFlat Site B hB0 aSpace.hom := by
    show Stacks.AlgebraicGeometry.Space.IsFlat Site B hB0
      (StacksBridge.spaceRestrictionMap k.hom hkS)
    exact StacksBridge.isFlat_spaceRestrictionMap_of_presheaf_isOpenImmersion k.hom hkS hk
  let P : Stacks.CategoryTheory.Bicategory.TwoCommSq
      (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0 aSpace.hom).val f :=
    ⟨StacksBridge.toCatFiberedInGroupoids Site B hB0
        (StackOver.twoFibreProduct πOver kOver),
      StacksBridge.toCatFiberedInGroupoidsMap Site B hB0
          (StackOver.twoFibreProductSnd πOver kOver) ≫ eAmap,
      StacksBridge.toCatFiberedInGroupoidsMap Site B hB0
        (StackOver.twoFibreProductFst πOver kOver), isoQ⟩
  have hcatP : Stacks.AlgebraicGeometry.Stack.IsCategoricalModuliSpace Site B hB0 PA P.fst :=
    hunif PA aSpace hflat P hP
  -- Restrict `π'Over` and factor it through `P.fst`.
  obtain ⟨g, hgform⟩ := StacksBridge.exists_restrictionMap_to_space Site hB0
    (StackOver.twoFibreProduct πOver kOver) (Over.mk q') π'Over
  let PM' : Stacks.AlgebraicGeometry.AlgebraicSpaces Site B hB0 :=
    ⟨(StacksBridge.spaceRestriction Site B hB0 M'.obj q'.hom).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 M'.obj M'.property
        q'.hom πM' hπM'U⟩
  obtain ⟨hfac, ⟨isoFac⟩, -⟩ := hcatP PM' g
  -- Lift the factor to a native map `A ⟶ M'`.
  obtain ⟨σnat, ⟨hσover, hσpt⟩, -⟩ :=
    StacksBridge.existsUnique_hom_of_spaceRestriction Site B hB0 A.property.isSheaf
      M'.property.isSheaf (k ≫ q).hom q'.hom πA hπAU hfac.hom
  let σ : A ⟶ M' := ObjectProperty.homMk σnat
  -- The composite over `B` of the native second projection with `σ`.
  let compOver : StackOver.Hom (StackOver.twoFibreProduct πOver kOver)
      (StackOver.ofAlgSpace (Over.mk q')) :=
    StackOver.Hom.mk'
      ((StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat)) (by
        intro T x
        exact (pt_ofPresheafHom q'.hom T _).trans
          ((congrArg (q'.hom.app (op T)) (pt_ofPresheafHom σnat T _)).trans
          ((congrArg (fun φ => φ.app (op T) (pt A.obj
              (((StackOver.twoFibreProductSnd πOver kOver).left.app
                (.mk (op T))).toFunctor.obj x))) hσover).trans
            ((StackOver.twoFibreProductSnd πOver kOver).str_app T x))))
  have hcompLeft : compOver.left =
      (StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat) :=
    StackOver.Hom.toStrongTrans_mk' _ _
  -- The composite realizes `g` on the restricted product.
  have hcompReal : ∀ a : StacksBridge.ToBigFppfObj Site B hB0
        (StackOver.twoFibreProduct πOver kOver),
      ∃ x : (StacksBridge.spaceRestriction Site B hB0 M'.obj q'.hom).toFunctor.obj
          (op a.base),
        x.1 = pt M'.obj
            ((compOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        g.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 a) =
          ⟨a.base, Discrete.mk x⟩ := by
    intro a
    obtain ⟨xA, hxA1, hfst_a⟩ := hfst a
    refine ⟨hfac.hom.app (op a.base) xA, ?_, ?_⟩
    · calc (hfac.hom.app (op a.base) xA).1 =
            σnat.app (op a.base.left.obj) xA.1 := hσpt (op a.base) xA
        _ = σnat.app (op a.base.left.obj)
              (pt A.obj (((StackOver.twoFibreProductSnd πOver kOver).left.app
                (.mk (op a.base.left.obj))).toFunctor.obj a.fiber)) :=
            congrArg (σnat.app (op a.base.left.obj)) hxA1
        _ = pt M'.obj
              ((compOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj
                a.fiber) := by
            rw [hcompLeft]
            exact (pt_ofPresheafHom σnat a.base.left.obj _).symm
    · have hobj : (P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
          hfac.hom).val).hom.obj
          (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 a) =
          ⟨a.base, Discrete.mk (hfac.hom.app (op a.base) xA)⟩ := by
        change (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
          hfac.hom).val.hom.obj
          (P.fst.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 a)) = _
        have hfsta : P.fst.hom.obj
            (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 a) =
            ⟨a.base, Discrete.mk xA⟩ := hfst_a
        rw [hfsta]
        exact Stacks.AlgebraicGeometry.Stack.associatedMap_obj Site B hB0 hfac.hom
          ⟨a.base, Discrete.mk xA⟩
      have hge := Stacks.AlgebraicGeometry.Stack.hom_eq_of_hom₂ Site B hB0 isoFac.hom
      exact (congrArg (fun m => m.hom.obj
        (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 a)) hge).symm.trans hobj
  obtain ⟨p0, -, huniq⟩ :=
    StacksBridge.existsUnique_stackHom_of_restrictionMap_to_space Site hB0
      (StackOver.twoFibreProduct πOver kOver) hPalg hAP (Over.mk q') πM' hπM'U g
  have hcompEq : compOver = π'Over :=
    (huniq compOver hcompReal).trans (huniq π'Over hgform).symm
  have hcNatEq : (StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat) = π'Over.left :=
    hcompLeft.symm.trans (congrArg Over.Hom.left hcompEq)
  -- Transport the identity modification along the setup equalities.
  refine ⟨σ, ⟨?_⟩⟩
  have hstackEq : (StackOver.twoFibreProduct πOver kOver).X =
      twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom) :=
    congrArg₂ twoFibreProductStack hπOverLeft hkOverLeft
  have htype : StackInGroupoids.Hom (StackOver.twoFibreProduct πOver kOver).X
        (ofAlgSpace M') =
      StackInGroupoids.Hom (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)) (ofAlgSpace M') :=
    congrArg (fun S => StackInGroupoids.Hom S (ofAlgSpace M')) hstackEq
  have hsndHEq : HEq (StackOver.twoFibreProductSnd πOver kOver).left
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)) := by
    show HEq (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πOver.left kOver.left) _
    rw [hπOverLeft, hkOverLeft]
    exact HEq.rfl
  have hvcompHEq : ∀ {S S' T U : StackInGroupoids.{u}} (_hS : S = S')
      {a : S.toSchPseudofunctor.StrongTrans T.toSchPseudofunctor}
      {a' : S'.toSchPseudofunctor.StrongTrans T.toSchPseudofunctor}
      {b : T.toSchPseudofunctor.StrongTrans U.toSchPseudofunctor}
      {b' : T.toSchPseudofunctor.StrongTrans U.toSchPseudofunctor},
      HEq a a' → b = b' → HEq (a.vcomp b) (a'.vcomp b') := by
    intro S S' T U hS a a' b b' h hb
    subst hS
    subst hb
    have haa' : a = a' := eq_of_heq h
    subst haa'
    exact HEq.rfl
  have hHEqComp : HEq ((StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom σ.hom)) :=
    @hvcompHEq (StackOver.twoFibreProduct πOver kOver).X
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      (ofAlgSpace A) (ofAlgSpace M')
      hstackEq
      (StackOver.twoFibreProductSnd πOver kOver).left
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      (HodgeAtoms.Stack.ofPresheafHom σnat)
      (HodgeAtoms.Stack.ofPresheafHom σ.hom)
      hsndHEq rfl
  have hcCast : cast htype ((StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat)) =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom σ.hom) :=
    eq_of_heq ((cast_heq htype _).trans hHEqComp)
  have hpCast : cast htype π'Over.left = π' :=
    eq_of_heq ((cast_heq htype π'Over.left).trans hπ'HEq)
  have hcastEq : cast htype π'Over.left =
      cast htype ((StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat)) :=
    (congrArg (cast htype) hcNatEq).symm
  have h1 : Pseudofunctor.StrongTrans.Modification
      (cast htype ((StackOver.twoFibreProductSnd πOver kOver).left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom σnat)))
      (cast htype π'Over.left) := by
    rw [hcastEq]
    exact Pseudofunctor.StrongTrans.Modification.id _
  rw [hcCast, hpCast] at h1
  exact h1

end HodgeAtoms.Stack
