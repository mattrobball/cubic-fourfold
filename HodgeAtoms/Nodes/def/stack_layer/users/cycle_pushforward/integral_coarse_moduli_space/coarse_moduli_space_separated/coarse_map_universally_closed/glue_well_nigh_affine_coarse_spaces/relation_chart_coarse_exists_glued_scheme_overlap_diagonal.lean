module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The diagonal overlap: for `O` with coarse scheme `U`, the coarse scheme `V` of
`O ×_D O` maps to `U` by an isomorphism, and the two projection maps `f, g : V ⟶ U`
coincide. This is the diagonal step for
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlap`: both
projections followed by `w` agree on points since `o` identifies the two objects in `D`,
so `f = g` by initiality of `wV`; the inverse to `f` comes from initiality of `w`
applied to the diagonal `O ⟶ O ×_D O` followed by `wV`, and the two composites are
identities by the two uniqueness statements (one of them after composing with the
monomorphism `f`). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_diagonal"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapDiagonal
    {O D : StackInGroupoids.{u}} (o : StackInGroupoids.Hom O D)
    {U V : Scheme.{u}} (w : StackInGroupoids.Hom O (schemeStack U))
    (f g : V ⟶ U) (hfm : Mono f)
    (wV : StackInGroupoids.Hom (twoFibreProductStack o o) (schemeStack V))
    (hwinit : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hinitV : ∀ (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack o o) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj V ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (wV.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hcompatf : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wV.vcomp (ofPresheafHom (yoneda.map f)))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} o o).vcomp w)))
    (hcompatg : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wV.vcomp (ofPresheafHom (yoneda.map g)))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} o o).vcomp w)))
    (hpt : ∀ (T : Scheme.{u}) (z z' : O.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((o.app ⟨op T⟩).toFunctor.obj z) ≅
        ((o.app ⟨op T⟩).toFunctor.obj z')) →
      pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) =
        pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z'))) :
    IsIso f ∧ f = g := by
  classical
  haveI := hfm
  -- Points of a modification into a scheme stack.
  have hpt_of_mod : ∀ {P : StackInGroupoids.{u}} {U' : Scheme.{u}}
      {α β : StackInGroupoids.Hom P (schemeStack U')}
      (h : Nonempty (Pseudofunctor.StrongTrans.Modification α β))
      (T : Scheme.{u}) (z : P.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U') (((α.app ⟨op T⟩).toFunctor.obj z)) =
        pt (yoneda.obj U') (((β.app ⟨op T⟩).toFunctor.obj z)) := by
    intro P U' α β h T z
    exact modification_pointwise_iff.mp h T z
  -- The diagonal O ⟶ O ×_D O.
  set δ : StackInGroupoids.Hom O (twoFibreProductStack o o) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} o o (𝟙 _) (𝟙 _) (Iso.refl _) with hδdef
  have hδfst : ∀ (T : Scheme.{u}) (z : O.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U)
        (((w.app ⟨op T⟩).toFunctor.obj
          ((((δ.app ⟨op T⟩).toFunctor.obj z).fst)))) =
        pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) := by
    intro T z
    have hm := (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} o o
      (𝟙 _) (𝟙 _) (Iso.refl _)).hom.as
    exact hom_eq (yoneda.obj U)
      (((w.app ⟨op T⟩).toFunctor.map ((hm.app ⟨op T⟩).toNatTrans.app z)))
  -- The two projections followed by w agree on points, hence f = g.
  have hmod12 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} o o).vcomp w)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} o o).vcomp w)) :=
    modification_pointwise_iff.mpr (fun T z => hpt T z.fst z.snd ⟨z.iso⟩)
  have hinj : ∀ {X Y : Scheme.{u}} {a b : X ⟶ Y},
      AlgSpace.ofScheme.map a = AlgSpace.ofScheme.map b → a = b := by
    intro X Y a b hab
    have h2 := congrArg
      (fun d : AlgSpace.ofScheme.obj X ⟶ AlgSpace.ofScheme.obj Y => d.hom) hab
    rw [AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom] at h2
    exact CategoryTheory.yoneda.map_injective h2
  have hfg : f = g := by
    obtain ⟨d, -, huniq⟩ := hinitV (AlgSpace.ofScheme.obj U)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} o o).vcomp w)
    have hdf : AlgSpace.ofScheme.map f = d := by
      apply huniq
      obtain ⟨mf⟩ := hcompatf
      obtain ⟨m12⟩ := hmod12
      rw [AlgSpace.ofScheme_map_hom]
      exact ⟨mf.vcomp m12⟩
    have hdg : AlgSpace.ofScheme.map g = d := by
      apply huniq
      rw [AlgSpace.ofScheme_map_hom]
      exact hcompatg
    exact hinj (hdf.trans hdg.symm)
  -- The inverse α : U ⟶ V from initiality of w at the diagonal followed by wV.
  obtain ⟨d0, hd0, -⟩ := hwinit (AlgSpace.ofScheme.obj V) (δ.vcomp wV)
  set α : U ⟶ V := CategoryTheory.yonedaEquiv d0.hom with hαdef
  have hd0pt : ∀ (T : Scheme.{u}) (z : O.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) ≫ α =
        pt (yoneda.obj V)
          (((wV.app ⟨op T⟩).toFunctor.obj (((δ.app ⟨op T⟩).toFunctor.obj z)))) := by
    intro T z
    have hz := hpt_of_mod hd0 T z
    have hnat : d0.hom.app (op T)
          (pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))) =
        pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) ≫ α := by
      have h1 : d0.hom.app (op T)
            ((yoneda.obj U).map
              (pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))).op (𝟙 U)) =
          ((AlgSpace.ofScheme.obj V).obj).map
            (pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))).op
            (d0.hom.app (op U) (𝟙 U)) :=
        d0.hom.naturality_apply _ _
      have h2 : (yoneda.obj U).map
            (pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))).op (𝟙 U) =
          pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) := by simp
      rw [hαdef]
      exact (congrArg (d0.hom.app (op T)) h2.symm).trans (h1.trans rfl)
    exact hnat.symm.trans hz
  have hcompatf_pt : ∀ (T : Scheme.{u})
      (z : (twoFibreProductStack o o).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj V) (((wV.app ⟨op T⟩).toFunctor.obj z)) ≫ f =
        pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z.fst)) :=
    fun T z => modification_pointwise_iff.mp hcompatf T z
  -- α ≫ f = 𝟙 U by uniqueness for w.
  obtain ⟨d1, -, huniq1⟩ := hwinit (AlgSpace.ofScheme.obj U) w
  have hid1 : (𝟙 (AlgSpace.ofScheme.obj U) :
      AlgSpace.ofScheme.obj U ⟶ AlgSpace.ofScheme.obj U) = d1 := by
    apply huniq1
    refine modification_pointwise_iff.mpr (fun T z => ?_)
    show pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) ≫ (𝟙 U) =
      pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))
    exact Category.comp_id _
  have hαfmap : AlgSpace.ofScheme.map (α ≫ f) = d1 := by
    apply huniq1
    refine modification_pointwise_iff.mpr (fun T z => ?_)
    show pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z)) ≫ (α ≫ f) =
      pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj z))
    rw [← Category.assoc, hd0pt, hcompatf_pt, hδfst]
  have hαf : α ≫ f = 𝟙 U :=
    hinj (hαfmap.trans hid1.symm |>.trans (AlgSpace.ofScheme.map_id U).symm)
  -- f ≫ α = 𝟙 V by uniqueness for wV, cancelling the monomorphism f.
  obtain ⟨e1, -, huniqe⟩ := hinitV (AlgSpace.ofScheme.obj V) wV
  have hide : (𝟙 (AlgSpace.ofScheme.obj V) :
      AlgSpace.ofScheme.obj V ⟶ AlgSpace.ofScheme.obj V) = e1 := by
    apply huniqe
    refine modification_pointwise_iff.mpr (fun T p => ?_)
    show pt (yoneda.obj V) (((wV.app ⟨op T⟩).toFunctor.obj p)) ≫ (𝟙 V) =
      pt (yoneda.obj V) (((wV.app ⟨op T⟩).toFunctor.obj p))
    exact Category.comp_id _
  have hfαmap : AlgSpace.ofScheme.map (f ≫ α) = e1 := by
    apply huniqe
    refine modification_pointwise_iff.mpr (fun T p => ?_)
    show pt (yoneda.obj V) (((wV.app ⟨op T⟩).toFunctor.obj p)) ≫ (f ≫ α) =
      pt (yoneda.obj V) (((wV.app ⟨op T⟩).toFunctor.obj p))
    apply (CategoryTheory.cancel_mono f).mp
    rw [Category.assoc, Category.assoc, hαf, Category.comp_id]
  have hfα : f ≫ α = 𝟙 V :=
    hinj (hfαmap.trans hide.symm |>.trans (AlgSpace.ofScheme.map_id V).symm)
  exact ⟨⟨α, hfα, hαf⟩, hfg⟩

end HodgeAtoms.Stack
