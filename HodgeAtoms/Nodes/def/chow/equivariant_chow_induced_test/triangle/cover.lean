module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The objects of a stack lift fppf locally along any smooth surjective atlas. -/
theorem isLocallyEssSurj_of_representable_smooth_surjective {Z : StackInGroupoids.{u}}
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) Z)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (hu : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    a.IsLocallyEssSurj Scheme.fppfTopology := by
  constructor
  intro V y
  obtain ⟨w, p, q, hf, hl, he⟩ := fppf_cover_of_representable_smooth_surjective a hs hu ⟨V, y⟩
  have := Z.isGroupoid w.base
  let x := ((schemeStack U).toSchPseudofunctor.map q.base.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩
  let i : (a.app ⟨op w.base⟩).toFunctor.obj x ≅
      (Z.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj y :=
    a.naturalityObjIso q.base.op.toLoc ⟨⟨𝟙 U⟩⟩ ≪≫ (asIso q.fiber).symm ≪≫ asIso p.fiber
  refine ⟨_, generate_singleton_mem_fppf p.base, ?_⟩
  rintro W _ ⟨_, g, _, hg, rfl⟩
  cases hg
  exact ⟨_, ⟨a.restrictImageIso (z := y) (f := p.base) (x := x) g
    ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso i)⟩⟩

end HodgeAtoms.Stack
