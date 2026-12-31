module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import StacksFrontier.Homology.Injectives.DerivedCategory.Existence
public import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The canonical big flat site of a groupoid-valued pseudofunctor on schemes over a
scheme exists, and abelian sheaves on its induced big flat topology have a derived
category. -/
theorem exists_stackBigFlatSite_and_hasDerivedCategory {S : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    Nonempty (Σ site : @StackBigFlatSite S F (fun T => hF (op T)),
      HasDerivedCategory.{1}
        (Sheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
          site.siteTopology) AddCommGrpCat.{1})) := by
  have hΓOver : Presheaf.IsSheaf (Scheme.fppfTopology.over S)
      ((Over.forget S).op ⋙ Scheme.Γ) :=
    ((Scheme.fppfTopology.overPullback CommRingCat.{0} S).obj
      ⟨Scheme.Γ, GrothendieckTopology.isSheaf_Γ Scheme.fppfTopology⟩).property
  have hCarrier : Presheaf.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology
        (Scheme.fppfTopology.over S))
      ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ (Over.forget S).op ⋙ Scheme.Γ) :=
    (Pseudofunctor.CoGrothendieck.forget F).op_comp_isSheaf_of_isSheaf
      ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology
        (Scheme.fppfTopology.over S))
      (Scheme.fppfTopology.over S) ((Over.forget S).op ⋙ Scheme.Γ) hΓOver
  let site : @StackBigFlatSite S F (fun T => hF (op T)) :=
    { siteTopology :=
        (Pseudofunctor.CoGrothendieck.forget F).inducedTopology
          (Scheme.fppfTopology.over S)
      siteTopology_eq := rfl
      carrierSheaf := ⟨_, hCarrier⟩
      carrierSheaf_eq := rfl }
  have : IsGrothendieckAbelian.{1}
      (Sheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) AddCommGrpCat.{1}) :=
    Stacks.CategoryTheory.Sheaf.isGrothendieckAbelian_of_small
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) AddCommGrpCat.{1}
  exact ⟨⟨site, Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{1} _⟩⟩

/-- On the induced big flat topology of any big flat site, composition of sheaves of
commutative rings along the forgetful functor to rings, sheafification of abelian
sheaves in universe 1, and the local-bijectivity of sheafification equivalences are
available. -/
theorem stackBigFlatSite_instances {S : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    Nonempty (GrothendieckTopology.HasSheafCompose
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) (forget₂ CommRingCat.{1} RingCat.{1}) ∧
    HasSheafify ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) AddCommGrpCat.{1} ∧
    ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology).WEqualsLocallyBijective AddCommGrpCat.{1}) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
