module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.rigid
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_of_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_deligne_mumford_of_fiberwiseEquiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.bundle_charts_is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport rigidity for endomorphisms to an equivalent target. -/
theorem rigid_equiv_transfer {S : Scheme.{u}} {Q Z : StackOver S}
    {U : SchPseudofunctor.{u}} (a : U ⟶ Q.X.toSchPseudofunctor)
    (rigid : IsDeligneMumford Q.X → dmFiniteTypeProperStacks.IsSeparatedStack Q →
      ∀ f g : StackOver.Hom Q Q,
        (@Iso (U ⟶ Q.X.toSchPseudofunctor) _ (a ≫ f.left) (a ≫ g.left)) →
        Nonempty (@Iso (Q.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor) _ f.left g.left))
    (hZ : IsSeparatedDMFiniteType Z) (f g : StackOver.Hom Q Z)
    (hg : ∀ b : Scheme.{u}ᵒᵖ, (g.left.app ⟨b⟩).toFunctor.IsEquivalence)
    (i : @Iso (U ⟶ Z.X.toSchPseudofunctor) _ (a ≫ f.left) (a ≫ g.left)) :
    Nonempty (@Iso (Q.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _ f.left g.left) := by
  let p : Q.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := f.left
  let q : Q.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := g.left
  have he : ∀ b, (q.app b).toFunctor.IsEquivalence := fun b => hg b.as
  have hDM := isDeligneMumford_of_fiberwiseEquiv (X := Q.X) (Y := Z.X) q
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun U => hg (op U))) hZ.1
  have hs := isSeparatedStack_of_fibrewiseFullyFaithful (𝒰 := Q) (𝒳 := Z) q
    (fun b => (q.app ⟨b⟩).toFunctor.asEquivalence.fullyFaithfulFunctor)
    hZ.2.1 hDM.isAlgebraicStack (StackOver.Hom.str_app g)
  let idZ : StackOver.Hom Z Z := 𝟙 (StackOver.toOver Z)
  let t : StackOver.Hom Q Z := StackOver.Hom.mk' (𝒳 := Q) (𝒴 := Z)
    (q.vcomp idZ.left) (fun U x => (StackOver.Hom.str_app idZ U
      ((q.app ⟨op U⟩).toFunctor.obj x)).trans (StackOver.Hom.str_app g U x))
  obtain ⟨j, _, ⟨hc⟩, _⟩ := exists_quasiInverse_over_isTwoCartesian (C := Q) (N := Z) (Y' := Z)
    t idZ g rfl (fun U => hg (op U))
  let r : Z.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := j.left
  have c : r ≫ q ≅ 𝟙 Z.X.toSchPseudofunctor := hc
  have k : a ≫ p ≫ r ≅ a ≫ q ≫ r :=
    (α_ a p r).symm ≪≫ Bicategory.whiskerRightIso i r ≪≫ α_ a q r
  let b (z : StackOver.Hom Q Z) : StackOver.Hom Q Q :=
    StackOver.Hom.mk' (𝒳 := Q) (𝒴 := Q) (z.left.vcomp r) (fun U x =>
      (StackOver.Hom.str_app j U ((z.left.app ⟨op U⟩).toFunctor.obj x)).trans
        (StackOver.Hom.str_app z U x))
  obtain ⟨v⟩ := rigid hDM hs (b f) (b g) k
  have w : p ≫ r ≅ q ≫ r := v
  exact ⟨(ρ_ p).symm ≪≫ Bicategory.whiskerLeftIso p c.symm ≪≫ (α_ p r q).symm ≪≫
    Bicategory.whiskerRightIso w q ≪≫ α_ q r q ≪≫ Bicategory.whiskerLeftIso q c ≪≫ ρ_ q⟩

/-- Rigidity on the atlas with a separated DM target presented by the same quotient. -/
theorem quotientAtlas_rigid_equiv {S : Scheme.{u}} {G : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hG : IsSplitTorusOver G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Z : StackOver S) (hZ : IsSeparatedDMFiniteType Z)
    (f g : StackOver.Hom (stackActionQuotient G X A) Z)
    (hg : ∀ b : Scheme.{u}ᵒᵖ, (g.left.app ⟨b⟩).toFunctor.IsEquivalence)
    (i : @Iso ((StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor) _ ((stackActionQuotientAtlasMap G X A).left ≫ f.left)
      ((stackActionQuotientAtlasMap G X A).left ≫ g.left)) :
    Nonempty (@Iso ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      _ f.left g.left) := by
  let Q := stackActionQuotient G X A
  let a : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor ⟶
    Q.X.toSchPseudofunctor := (stackActionQuotientAtlasMap G X A).left
  exact rigid_equiv_transfer (Q := Q) (Z := Z) a
    (fun hDM hs => quotientAtlas_rigid hG X (stackActionQuotientSliceStack G X A) hDM hs A)
    hZ f g hg i

end HodgeAtoms.Stack
