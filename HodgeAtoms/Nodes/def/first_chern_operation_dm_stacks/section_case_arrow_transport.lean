module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_direct_arrow
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_natural_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_transport
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_arrow

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

/-- An arrow comparison over the restricted structure sheaf suffices for
the direct image comparison, using chart ring maps for the scalar laws. -/
@[blueprint "HodgeAtoms.Stack.nativeLift_arrow_iso_restrictScalars"]
theorem nativeLift_arrow_iso_restrictScalars {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack W) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    {A B : W.Modules} (f : A ⟶ B)
    {C D : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (g : C ⟶ D)
    {M N : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor)}
    (t : M ⟶ N)
    (e : Arrow.mk t ≅ Arrow.mk
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).map g)) :
    let G := zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu
    ∀ (a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U)))
      (b : ∀ U : W.Opens, Γ(B, U) ≃+ N.val.obj (op (G.obj U))),
    (∀ (U : W.Opens) (s : Γ(A, U)),
      t.val.app (op (G.obj U)) (a U s) = b U (f.app U s)) →
    (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
      M.val.map (G.map i).op (a V s) = a U (A.presheaf.map i.op s)) →
    (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(B, V)),
      N.val.map (G.map i).op (b V s) = b U (B.presheaf.map i.op s)) →
    (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
      a U (r • s) = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U))
        from zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) • a U s) →
    (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(B, U)),
      b U (r • s) = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U))
        from zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) • b U s) →
    let P := Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford W))
    Nonempty (Arrow.mk ((nativeZariskiModuleLift W).map f) ≅
      Arrow.mk ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)).map (P.map g))) := by
  intro G a b h ha hb sa sb
  obtain ⟨a', ea, ra, ma⟩ := chartFamily_restrictScalars u hu (A := A) (C := C)
    (Arrow.leftFunc.mapIso e) a ha sa
  obtain ⟨b', eb, rb, mb⟩ := chartFamily_restrictScalars u hu (A := B) (C := D)
    (Arrow.rightFunc.mapIso e) b hb sb
  refine nativeLift_arrow_iso_chart hX u hu f g a' b' ?_ ra rb ma mb
  intro U s
  rw [ea, eb, ← h]
  have w := congrArg (fun k => k.val.app (op (G.obj U))) e.hom.w
  exact ConcreteCategory.congr_hom w (a U s)

end HodgeAtoms.Stack
