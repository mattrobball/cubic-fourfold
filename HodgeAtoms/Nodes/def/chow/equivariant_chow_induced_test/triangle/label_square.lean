module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.labelled
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import TauCeti.CategoryTheory.Discrete.Basic

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Over the base point the projection to labels is fully faithful. -/
theorem point_label_projection {S : Scheme.{u}} (G : Grp (Over S))
    [ModObj G.X (Over.mk (𝟙 S))]
    (A : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u,u+1})
    (h : A = (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u,u+1}).toPseudofunctor') :
    (Pseudofunctor.Grothendieck.forget A).Full ∧ (Pseudofunctor.Grothendieck.forget A).Faithful := by
  have hobj : ∀ a (x y : A.obj a), x = y := by
    subst A
    intro a x y
    apply ULift.ext
    apply Discrete.ext
    exact Over.mkIdTerminal.hom_ext _ _
  have hhom : ∀ a (x y : A.obj a), Subsingleton (x ⟶ y) := by
    subst A
    intro a x y
    exact @IsDiscrete.subsingleton (ULift.{u+1} (Discrete (a.as.base.unop ⟶ Over.mk (𝟙 S)))) _
      (CategoryTheory.isDiscrete_ulift _) x y
  constructor
  · exact ⟨fun {x y} f => ⟨⟨f, eqToHom (hobj _ _ _)⟩, rfl⟩⟩
  · constructor
    intro x y f g hfg
    exact Pseudofunctor.Grothendieck.Hom.ext _ _ hfg ((hhom _ _ _).elim _ _)

local notation "M" => Pseudofunctor.Grothendieck.map
local notation "P" => Pseudofunctor.Grothendieck.forget

/-- Canonical comparison over the identity of labels for precomposition
of an equivariant map to the point. -/
theorem labelledPrecomp_square {C D : Type*} [Category* C] [Category* D]
    {F G : LocallyDiscrete C ⥤ᵖ Cat} (K : D ⥤ C) (t : F ⟶ G)
    (s : K.toPseudofunctor.comp F ⟶ K.toPseudofunctor.comp G)
    [(P G).Full] [(P G).Faithful] :
    ∃ i : grothendieckPrecomp K F ⋙ M t ≅ M s ⋙ grothendieckPrecomp K G,
      ∀ z, (i.hom.app z).base = 𝟙 (K.obj z.base) := by
  let p := P G
  let j (z : (K.toPseudofunctor.comp F).Grothendieck) :
      (M t).obj ((grothendieckPrecomp K F).obj z) ≅
        (grothendieckPrecomp K G).obj ((M s).obj z) := p.preimageIso (Iso.refl (K.obj z.base))
  have hj (z) : p.map (j z).hom = 𝟙 (K.obj z.base) := p.map_preimage _
  refine ⟨NatIso.ofComponents j ?_, hj⟩
  intro x y f
  apply p.map_injective
  rw [p.map_comp, p.map_comp, hj, hj]
  exact (Category.comp_id (K.map f.base)).trans (Category.id_comp _).symm
end HodgeAtoms.Stack
