module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_field_iso
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_modification
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- A dense representable open chart and a representable étale surjective chart of the same
normalization source, at points with the same image in the source, have a common refinement:
an open subscheme of the étale chart scheme containing the chart point, étale over the open
chart scheme and sending the point to the open-chart point, compatible over the source. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility.pullback_order.common_refinement"]
theorem exists_etaleCommonRefinement_open_chart {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (z : U)
    (T : Scheme.{u}) [IsLocallyNoetherian T]
    (p : StackInGroupoids.Hom (schemeStack T) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (y : T)
    (hy : StackPoints.ofScheme p y = StackPoints.ofScheme i z) :
    ∃ (O : T.Opens) (hyO : y ∈ O) (q : O.toScheme ⟶ U),
      Etale q ∧ q ⟨y, hyO⟩ = z ∧
      ∃ tO : StackInGroupoids.Hom (schemeStack O.toScheme) N.source.X,
        Nonempty (Pseudofunctor.StrongTrans.Modification tO
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp p)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification tO
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).vcomp i)) := by
  classical
  -- Step 1: represent the 2-fibre product of `i` and `p` by a scheme, open over `T`.
  obtain ⟨Orep, W0, e, hιopen⟩ := hi.2.2 T p
  have : IsOpenImmersion (yoneda.preimage (e.inv ≫ Orep.toBase)) := hιopen
  let ι : W0 ⟶ T := yoneda.preimage (e.inv ≫ Orep.toBase)
  have hι_eq : yoneda.map ι = e.inv ≫ Orep.toBase := yoneda.map_preimage _
  let φ : yoneda.obj W0 ⟶ Orep.space := e.inv
  have hφ_b : φ ≫ Orep.toBase = yoneda.map ι := (yoneda.map_preimage _).symm
  -- The swapped representation, on the same representing space.
  let swapFunctor : ∀ (b₀ : Scheme.{u}ᵒᵖ),
      CategoricalPullback (i.app ⟨b₀⟩).toFunctor (p.app ⟨b₀⟩).toFunctor ⥤
        CategoricalPullback (p.app ⟨b₀⟩).toFunctor (i.app ⟨b₀⟩).toFunctor := fun b₀ =>
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i p).app ⟨b₀⟩).toFunctor
  have swapIsEquiv : ∀ (b₀ : Scheme.{u}ᵒᵖ), (swapFunctor b₀).IsEquivalence := fun b₀ =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} i p ⟨b₀⟩
  have swapNat : ∀ {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i p u ⋙ swapFunctor b₁' ≅
        swapFunctor b₀ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p i u := fun {b₀ b₁'} u =>
    (pointedEtaleChartRefinementSwapNaturality i p u).choose
  let O' : SpaceRep p i :=
    { space := Orep.space
      isAlgebraicSpace := Orep.isAlgebraicSpace
      equiv := fun b₀ => Orep.equiv b₀ ⋙ swapFunctor b₀
      isEquivalence := fun b₀ =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (Orep.equiv b₀) (swapFunctor b₀)
          (Orep.isEquivalence b₀) (swapIsEquiv b₀)
      naturality := fun {b₀ b₁'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Orep.naturality u) (swapFunctor b₁') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (Orep.equiv b₀) (swapNat u) ≪≫
          (Functor.associator _ _ _).symm }
  -- Step 2: the projection `W0 ⟶ U` is étale.
  obtain ⟨R', π₀, ha₀⟩ := hpEt.2.2 U i
  obtain ⟨eSpace, heSpace⟩ := space_representation_iso_over_base R' O'
  let π' : EtalePresentation Orep.space :=
    ⟨π₀.U, π₀.a ≫ eSpace.hom, π₀.isEtaleAtlas.comp_iso eSpace⟩
  have hπ'_eq : π'.a ≫ O'.toBase = π₀.a ≫ R'.toBase := by
    simp [π', Category.assoc, heSpace]
  let a0 : W0 ⟶ U := yoneda.preimage (φ ≫ O'.toBase)
  have ha0_eq : yoneda.map a0 = φ ≫ O'.toBase := yoneda.map_preimage _
  have ha0Et : Etale a0 := by
    refine (holdsViaSome_etale_iff_scheme_etale_component a0).1 ?_
    refine ⟨⟨π'.U, π'.a ≫ e.hom, π'.isEtaleAtlas.comp_iso e⟩, ?_⟩
    have hcomp : (π'.a ≫ e.hom) ≫ yoneda.map a0 = π'.a ≫ O'.toBase := by
      rw [ha0_eq]
      show (π'.a ≫ e.hom) ≫ (e.inv ≫ O'.toBase) = π'.a ≫ O'.toBase
      rw [← Category.assoc, Category.assoc π'.a e.hom e.inv, Iso.hom_inv_id,
        Category.comp_id]
    rw [hcomp, hπ'_eq]
    exact ha₀
  have hφ_a : φ ≫ O'.toBase = yoneda.map a0 := ha0_eq.symm
  -- Step 3: a point of `W0` over `y` and `z`, from the common field-valued point.
  obtain ⟨L, hL, iU, jV, hiU, hjV, ⟨eL⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint i p z y hy.symm
  let cL : CategoricalPullback (i.app ⟨op L⟩).toFunctor (p.app ⟨op L⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk iU), ULift.up (Discrete.mk jV), eL⟩
  have : (Orep.equiv (op L)).IsEquivalence := Orep.isEquivalence (op L)
  obtain ⟨z_obj, ⟨hz_iso⟩⟩ := Functor.EssSurj.mem_essImage (F := Orep.equiv (op L)) cL
  let zL : Orep.space.obj (op L) := pt Orep.space z_obj
  have hz_iso' : (Orep.equiv (op L)).obj (ULift.up (Discrete.mk zL)) ≅ cL := hz_iso
  have hz_V : Orep.toBase.app (op L) zL = jV := hom_eq (yoneda.obj T) hz_iso'.hom.snd
  have hz_U : O'.toBase.app (op L) zL = iU := hom_eq (yoneda.obj U) hz_iso'.hom.fst
  let g : yoneda.obj L ⟶ Orep.space := yonedaEquiv.symm zL
  have hg_V : g ≫ Orep.toBase = yoneda.map jV := by
    apply yonedaEquiv.injective
    change Orep.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ jV
    have hg0 : g.app (op L) (𝟙 L) = zL := by simp [g, yonedaEquiv]
    rw [hg0, hz_V, Category.id_comp]
  have hg_U : g ≫ O'.toBase = yoneda.map iU := by
    apply yonedaEquiv.injective
    change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iU
    have hg0 : g.app (op L) (𝟙 L) = zL := by simp [g, yonedaEquiv]
    rw [hg0, hz_U, Category.id_comp]
  let ℓ : L ⟶ W0 := yoneda.preimage (g ≫ e.hom)
  have hℓ_eq : yoneda.map ℓ = g ≫ e.hom := yoneda.map_preimage _
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨eS⟩⟩ := hS
    let _ := hK.toField
    let eS : S ≅ Spec (CommRingCat.of K) := eS
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨eS.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eS s₁, ← Scheme.hom_inv_apply eS s₂,
      Subsingleton.elim (eS.hom s₁) (eS.hom s₂)]
  obtain ⟨l₀⟩ := (fieldPoints hL).2
  let w0 : W0 := ℓ l₀
  have hιw : ι w0 = y := by
    have hcomp : ℓ ≫ ι = jV := by
      apply yoneda.map_injective
      calc yoneda.map (ℓ ≫ ι) = (g ≫ e.hom) ≫ (e.inv ≫ Orep.toBase) := by
            rw [Functor.map_comp, hℓ_eq, hι_eq]
        _ = g ≫ Orep.toBase := by
            rw [← Category.assoc, Category.assoc g e.hom e.inv, Iso.hom_inv_id,
              Category.comp_id]
        _ = yoneda.map jV := hg_V
    show ι (ℓ l₀) = y
    rw [← Scheme.Hom.comp_apply ℓ ι l₀, hcomp]
    exact hjV l₀
  have haw : a0 w0 = z := by
    have hcomp : ℓ ≫ a0 = iU := by
      apply yoneda.map_injective
      calc yoneda.map (ℓ ≫ a0) = (g ≫ e.hom) ≫ (e.inv ≫ O'.toBase) := by
            rw [Functor.map_comp, hℓ_eq, ha0_eq]
        _ = g ≫ O'.toBase := by
            rw [← Category.assoc, Category.assoc g e.hom e.inv, Iso.hom_inv_id,
              Category.comp_id]
        _ = yoneda.map iU := hg_U
    show a0 (ℓ l₀) = z
    rw [← Scheme.Hom.comp_apply ℓ a0 l₀, hcomp]
    exact hiU l₀
  -- Step 4: compatibility over the source for `W0`.
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)).vcomp i)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p)) :=
    pointedEtaleChartRefinementModification i p a0 ι Orep O' rfl (fun _ _ => rfl)
      φ hφ_b hφ_a
  -- Step 5: transport along the open range of `ι`.
  let Oopen : T.Opens := ι.opensRange
  have hyO : y ∈ Oopen := by
    rw [Scheme.Hom.mem_opensRange]
    exact ⟨w0, hιw⟩
  let eO : W0 ≅ Oopen.toScheme := ι.isoOpensRange
  let q : Oopen.toScheme ⟶ U := eO.inv ≫ a0
  have hqEt : Etale q := by
    show Etale (eO.inv ≫ a0)
    have : Etale eO.inv := inferInstance
    have : Etale a0 := ha0Et
    exact inferInstance
  have hqw : q ⟨y, hyO⟩ = z := by
    have hιapply : Oopen.ι (eO.hom w0) = y := by
      have h := congrArg (fun f : W0 ⟶ T => f w0) (Scheme.Hom.isoOpensRange_hom_ι ι)
      rw [Scheme.Hom.comp_apply] at h
      rw [h]
      exact hιw
    have h2 : eO.hom w0 = ⟨y, hyO⟩ := by
      apply Subtype.ext
      rw [← Scheme.Opens.ι_apply Oopen (eO.hom w0)]
      exact hιapply
    have hinv : eO.inv ⟨y, hyO⟩ = w0 := by
      rw [← h2]
      exact Scheme.hom_inv_apply eO w0
    show a0 (eO.inv ⟨y, hyO⟩) = z
    rw [hinv]
    exact haw
  -- Step 6: transport the compatibility over `W0` along `eO.inv`.
  have hscheme : eO.inv ≫ ι = Oopen.ι := by
    have h := Scheme.Hom.isoOpensRange_hom_ι ι
    calc eO.inv ≫ ι = eO.inv ≫ (eO.hom ≫ Oopen.ι) := by rw [← h]
      _ = Oopen.ι := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hST : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)) ≫
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map Oopen.ι) := by
    rw [← hscheme]
    rfl
  obtain ⟨mod0⟩ := hmod
  have η : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)).vcomp i))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p)) :=
    (Bicategory.whiskerLeft (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)) ⟨mod0⟩).as
  have stepA : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)).vcomp i))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Oopen.ι)).vcomp p) := by
    have h1 := η.vcomp (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) p).inv.as
    rw [hST] at h1
    exact h1
  have stepB : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)).vcomp i))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).vcomp i) :=
    (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)) i).inv.as
  refine ⟨Oopen, hyO, q, hqEt, hqw,
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eO.inv)).vcomp
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a0)).vcomp i),
    ⟨stepA⟩, ⟨stepB⟩⟩

end HodgeAtoms.Stack
