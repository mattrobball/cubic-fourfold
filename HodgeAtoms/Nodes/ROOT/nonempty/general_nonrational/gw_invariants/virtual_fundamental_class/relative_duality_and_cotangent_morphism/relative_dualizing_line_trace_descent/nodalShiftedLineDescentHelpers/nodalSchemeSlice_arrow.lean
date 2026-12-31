module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
/-- An arrow of étale scheme objects is marked by an étale scheme morphism, its comparison cell and a section pair between identity charts lying over that morphism. -/
theorem nodalSchemeSlice_arrow
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) :
    let D := fun z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))
    ∀ (z w : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g})) (g : D w ⟶ D z),
    ∃ (h : w.1 ⟶ z.1)
      (m : Cell(schemeStack w.1, X; w.2.val, (schemeStackMap h).vcomp z.2.val))
      (s : (sectionPairPresheaf (schemeStackMap h) (identityChart (AlgSpace.ofScheme.obj z.1))
        DM[z.1] DM[w.1]).obj (op (identityChart (AlgSpace.ofScheme.obj w.1)))),
      Etale h ∧ g.φ.hom = yoneda.map h ∧ HEq g.iso m ∧
      s.1 ≫ sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) =
        sliceMap (identityChart (AlgSpace.ofScheme.obj w.1)) ≫ AlgSpace.ofScheme.map h := by
  intro D z w g
  let h : w.1 ⟶ z.1 := AlgSpace.ofScheme.preimage g.φ
  have hh : g.φ.hom = yoneda.map h :=
    congrArg (fun k : AlgSpace.ofScheme.obj w.1 ⟶ AlgSpace.ofScheme.obj z.1 => k.hom)
      (AlgSpace.ofScheme.map_preimage g.φ).symm
  let V := (sliceForgetFunctor hX (D z)).obj (Over.mk g)
  have he : schemeStackMap h = V.v := by
    rw [schemeStackMap_def, ← hh]
    rfl
  have eh : Etale h := etale_of_isRepresentableWith_etale_schemeStackMap h (he.symm ▸ V.isEtale)
  refine Exists.intro h ?_
  rw [he]
  let k : V ⟶ identityChart (AlgSpace.ofScheme.obj z.1) :=
    (Stack.identityChart_isTerminal (AlgSpace.ofScheme.obj z.1)).some.from V
  let s := ((sectionPairFunctor V.v DM[z.1] DM[w.1]).map k).hom.app
    (op (identityChart (AlgSpace.ofScheme.obj w.1))) (chartIdentityPair DM[z.1] V)
  refine ⟨g.iso, s, eh, hh, HEq.rfl, ?_⟩
  have hs1 : s.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj w.1)) ≫ k.φ :=
    (Stack.sectionPairFunctor_map_fst V.v DM[z.1] DM[w.1] k
      (identityChart (AlgSpace.ofScheme.obj w.1)) (chartIdentityPair DM[z.1] V)).trans
      (congrArg (· ≫ k.φ) (chartIdentityPair_fst DM[z.1] V))
  have hkφ : k.φ ≫ sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) =
      AlgSpace.ofScheme.map h := by
    refine Eq.trans ?_ (AlgSpace.ofScheme.map_preimage g.φ).symm
    apply ObjectProperty.hom_ext
    ext C x
    exact (hom_eq (AlgSpace.ofScheme.obj z.1).obj (T := C.unop) (EtaleSiteHom.α k C x).hom).symm
  exact (congrArg (· ≫ sliceMap (identityChart (AlgSpace.ofScheme.obj z.1))) hs1).trans
    ((Category.assoc (sliceMap (identityChart (AlgSpace.ofScheme.obj w.1))) k.φ
      (sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)))).trans
      (congrArg (sliceMap (identityChart (AlgSpace.ofScheme.obj w.1)) ≫ ·) hkφ))

end HodgeAtoms
