module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.slice_pullback_free
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.isIso_over_of_basis
import StacksFrontier.AlgebraicGeometry.Spaces.ChartModuleRestrictionExact

/-!
# A map out of the pullback of a module which hits a basis on charts is an isomorphism

Let `φ` be a morphism of ringed topoi and `t : φ^* E ⟶ N` a map of sheaves of modules. Suppose that
the target site is covered by objects `V i` whose representable sheaves are the pullbacks of those of
objects `U i`, that `E` is free over `U i`, and that some sections of `φ^* E` over `V i` are sent by
`t` to a basis of `N` over every object above `V i`. Then `t` is an isomorphism.
-/

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {φ : Sheaf.RingedToposMorphism R T}
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ V : D, HasSheafify (K.over V) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : D, (K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [∀ V : D, (K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]

/-- A map out of the pullback of `E` which sends some sections to a basis of the target over each
member of a cover by charts on which `E` is free is an isomorphism. -/
theorem isIso_of_pullback_basis {E : SheafOfModules.{w} (ringCatSheaf R)}
    {N : SheafOfModules.{w} (ringCatSheaf T)} (t : (Sheaf.modulePullback R T φ).obj E ⟶ N)
    {I : Type*} (U : I → C) (V : I → D) (hV : K.CoversTop V)
    (χ : ∀ i, φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (U i))) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj (V i)))
    (hdat : ∀ i, Nonempty (ChartSliceData R T φ (U i) (V i) (χ i))) (n : I → ℕ)
    (hE : ∀ i, Nonempty (E.over (U i) ≅
      SheafOfModules.free (R := (ringCatSheaf R).over (U i)) (ULift.{w} (Fin (n i)))))
    (s : ∀ i, Fin (n i) → ((Sheaf.modulePullback R T φ).obj E).val.obj (op (V i)))
    (hs : ∀ (i : I) (W : D) (a : W ⟶ V i),
      ∃ b : Module.Basis (Fin (n i)) ((ringCatSheaf T).obj.obj (op W)) (N.val.obj (op W)),
        ∀ k, b k = N.val.map a.op (t.val.app (op (V i)) (s i k))) : IsIso t := by
  refine Stacks.SheafOfModules.isIso_of_isIso_overFunctor_map hV t fun i => ?_
  obtain ⟨dat⟩ := hdat i
  obtain ⟨e⟩ := hE i
  obtain ⟨f⟩ := dat.modulePullback_over_iso_free e
  choose b hb using hs i
  exact isIso_over_of_basis (R := ringCatSheaf T)
    (fun X x y => mul_comm (G := T.obj.obj X) x y) t (V i) f (s i) b hb

end HodgeAtoms.Stack
