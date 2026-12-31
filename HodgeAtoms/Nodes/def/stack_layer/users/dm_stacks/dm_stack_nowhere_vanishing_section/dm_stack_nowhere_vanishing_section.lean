module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- A section `ξ` of a locally free `O_Y`-module `F` on a Deligne–Mumford stack `Y` separated and
of finite type over a scheme `B` is nowhere vanishing: for every scheme `U`, every representable
étale `u : h_U ⟶ Y` and every point `p ∈ U`, the image of `ξ` in the fibre
`(F_U)_p ⊗_{O_{U,p}} κ(p)` of the Zariski restriction `F_U` is nonzero. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section"]
def IsNowhereVanishing {B : Scheme.{u}}
    (Y : {Y : StackOver B // IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y})
    (F : {F : SheafOfModules.{u + 1} (structureSheaf Y.val.X.toSchPseudofunctor) //
      F.IsLocallyFree})
    (ξ : F.val.sections) : Prop :=
  ∀ (U : Scheme.{u}) (u : (schemeStack U).toSchPseudofunctor.StrongTrans Y.val.X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
    (fun (M : SheafOfModules.{u + 1} U.ringCatSheaf)
        (σ : M.val.obj (op ⊤)) => by
      have hp : ∀ ⦃V : U.Opens⦄ (S : Sieve V)
          (hS : S ∈ Opens.grothendieckTopology U V) ⦃W : OpenNhds p⦄
          (f : (OpenNhds.inclusion p).obj W ⟶ V),
          ∃ (Z : U.Opens) (g : Z ⟶ V) (hg : S g)
            (T : OpenNhds p) (q : T ⟶ W) (a : (OpenNhds.inclusion p).obj T ⟶ Z),
              a ≫ g = (OpenNhds.inclusion p).map q ≫ f := by
        intro V S hS W f
        obtain ⟨Z, g, hg, hpZ⟩ := hS p (f.le W.property)
        exact ⟨Z, g, hg, ⟨W.val ⊓ Z, ⟨W.property, hpZ⟩⟩,
          homOfLE (by change W.val ⊓ Z ≤ W.val; exact inf_le_left),
          homOfLE (by change W.val ⊓ Z ≤ Z; exact inf_le_right), Subsingleton.elim _ _⟩
      letI : InitiallySmall.{u} (OpenNhds p) := initiallySmall_of_essentiallySmall _
      let R := (OpenNhds.inclusion p).op ⋙ U.presheaf
      let A := (OpenNhds.inclusion p).op ⋙ M.val.presheaf
      letI (i : (OpenNhds p)ᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj i)
          (A.obj i) := by
        dsimp [R, A]
        exact (M.val.obj ((OpenNhds.inclusion p).op.obj i)).isModule
      letI : Module (U.presheaf.stalk p)
          (((GrothendieckTopology.Point.ofIsCofiltered.{u} (OpenNhds.inclusion p) hp).presheafFiber
            (A := Ab.{u + 1})).obj M.val.presheaf) :=
        Limits.IsColimit.module.{u, u, u + 1} (R ⋙ forget₂ CommRingCat RingCat) A
          (fun f r m => by
            set_option backward.isDefEq.respectTransparency false in
              exact M.val.map_smul ((OpenNhds.inclusion p).op.map f) r m)
          (Limits.isColimitOfPreserves (forget₂ CommRingCat RingCat) (Limits.colimit.isColimit R))
          (GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{u}
            (A := Ab.{u + 1}) (OpenNhds.inclusion p) hp M.val.presheaf)
      letI : Module (U.presheaf.stalk p) (U.residueField p) :=
        (U.residue p).hom.toModule
      exact TensorProduct.tmul (U.presheaf.stalk p)
        (GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{u} (A := Ab.{u + 1})
          (OpenNhds.inclusion p) hp ⟨⊤, True.intro⟩ M.val.presheaf σ)
        (1 : U.residueField p) ≠ 0)
      ((zariskiRestriction Y.val.X.toSchPseudofunctor U u hu).obj F.val) (ξ.val _)

end HodgeAtoms.Stack
