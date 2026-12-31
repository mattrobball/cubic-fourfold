module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_composition_underlying
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api

/-!
# The base ring map of a square, on the image of a section

A square of ringed topoi with right hand morphism `δ` has a base ring map. On the image of the section
of the structure map of `δ` given by a retraction `a`, it is the pullback along the composite of the
square with `a`. So it depends only on that composite.
-/

public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

universe w

variable {CW CD CT CT' : Type w} [SmallCategory CW] [SmallCategory CD] [SmallCategory CT]
  [SmallCategory CT']
  {JW : GrothendieckTopology CW} {JD : GrothendieckTopology CD} {JT : GrothendieckTopology CT}
  {JT' : GrothendieckTopology CT'}
  {RW : Sheaf JW CommRingCat.{w}} {RD : Sheaf JD CommRingCat.{w}} {RT : Sheaf JT CommRingCat.{w}}
  {RT' : Sheaf JT' CommRingCat.{w}}

/-- On underlying sheaves of sets, the comparison of the inverse image along the identity with the
identity is the identity. -/
private theorem inverseImageIdentityComparison_inv_underlying (R : Sheaf JW CommRingCat.{w}) :
    (sheafCompose JW (forget CommRingCat.{w})).map
      ((inverseImageIdentityComparison JW).inv.app R) = 𝟙 _ := by
  let Q := sheafCompose JW (forget CommRingCat.{w})
  have h : Q.map ((inverseImageIdentityComparison JW).hom.app R) = 𝟙 _ := by
    refine (congrArg (fun m => Q.map m) (inverseImageIdentityComparison_hom_app JW R)).trans ?_
    ext V x
    rfl
  have hc := (Q.map_comp ((inverseImageIdentityComparison JW).inv.app R)
    ((inverseImageIdentityComparison JW).hom.app R)).symm.trans
      ((congrArg (fun m => Q.map m) ((inverseImageIdentityComparison JW).inv_hom_id_app R)).trans
        (Q.map_id _))
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h.symm).trans hc)

/-- On underlying sheaves of sets, the section given by a retraction is the comparison cell of the
retraction followed by the pullback of its structure map. -/
private theorem structureSheafSection_underlying (a : RingedToposMorphism RW RD)
    (δ : RingedToposMorphism RD RW) (r : RingedToposMorphism.Iso (a.comp δ) (RingedToposMorphism.id RW)) :
    (sheafCompose JW (forget CommRingCat.{w})).map (structureSheafSectionOfRingedRetraction a δ r).1 =
      r.toGeometricIso.alpha.inv.app ((sheafCompose JW (forget CommRingCat.{w})).obj RW) ≫
        δ.geometric.L.map ((sheafCompose JD (forget CommRingCat.{w})).map a.structureMap) := by
  let Q := sheafCompose JW (forget CommRingCat.{w})
  have h₂ : Q.map ((inverseImageTwoMorphismComparison r.toGeometricIso).inv.app RW) =
      r.toGeometricIso.alpha.inv.app (Q.obj RW) := by rfl
  have h₃ : Q.map ((ringedInverseImage δ.geometric).map a.structureMap) =
      δ.geometric.L.map ((sheafCompose JD (forget CommRingCat.{w})).map a.structureMap) := by rfl
  have h₁ := inverseImageCompositionComparison_underlying a δ
  have h₀ := inverseImageIdentityComparison_inv_underlying RW
  refine (congrArg (fun m => Q.map m) (structureSheafSectionOfRingedRetraction_fst a δ r)).trans ?_
  refine (Q.map_comp _ _).trans ((congrArg₂ (· ≫ ·) h₀ ((Q.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) h₂ ((Q.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₁ h₃))))).trans ?_)
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- On underlying sheaves of sets, the pullback of the section given by a retraction `a` of `δ`,
followed by the base ring map of a square, is the pullback along the composite of the square with
`a`. -/
@[blueprint "square_base_ring_map_of_section"]
theorem squareBaseRingMap_of_section
    (a : RingedToposMorphism RW RD) (δ : RingedToposMorphism RD RW)
    (r : RingedToposMorphism.Iso (a.comp δ) (RingedToposMorphism.id RW))
    (t : RingedToposMorphism RW RT) (i : RingedToposMorphism RT' RT)
    (s : RingedToposMorphism RD RT') (e : RingedToposMorphism.Iso (δ.comp t) (s.comp i))
    (M : RingedToposMorphism RW RT') (m : RingedToposMorphism.Iso (a.comp s) M) :
    (sheafCompose JT (forget CommRingCat.{w})).map
        ((ringedInverseImage t.geometric).map (structureSheafSectionOfRingedRetraction a δ r).1 ≫
          (squareBaseRingMap δ i s t e).1) =
      ((Functor.leftUnitor t.geometric.L).symm ≪≫
        Functor.isoWhiskerRight r.toGeometricIso.alpha.symm t.geometric.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft a.geometric.L e.toGeometricIso.alpha ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight m.toGeometricIso.alpha i.geometric.L).hom.app
          ((sheafCompose JW (forget CommRingCat.{w})).obj RW) ≫
        i.geometric.L.map ((sheafCompose JT' (forget CommRingCat.{w})).map M.structureMap) := by
  let QW := sheafCompose JW (forget CommRingCat.{w})
  let QD := sheafCompose JD (forget CommRingCat.{w})
  let QT := sheafCompose JT (forget CommRingCat.{w})
  let QT' := sheafCompose JT' (forget CommRingCat.{w})
  let A := QW.obj RW
  let α : a.geometric.L.obj A ⟶ QD.obj RD := QD.map a.structureMap
  have h₁ : QT.map ((ringedInverseImage t.geometric).map
      (structureSheafSectionOfRingedRetraction a δ r).1) =
      t.geometric.L.map (r.toGeometricIso.alpha.inv.app A) ≫
        t.geometric.L.map (δ.geometric.L.map α) := by
    have h : QT.map ((ringedInverseImage t.geometric).map
        (structureSheafSectionOfRingedRetraction a δ r).1) =
        t.geometric.L.map (QW.map (structureSheafSectionOfRingedRetraction a δ r).1) := by rfl
    refine h.trans ((congrArg (fun m => t.geometric.L.map m)
      (structureSheafSection_underlying a δ r)).trans ?_)
    exact Functor.map_comp _ _ _
  have h₂ := squareBaseRingMap_forget δ i s t e
  have hn : t.geometric.L.map (δ.geometric.L.map α) ≫
        e.toGeometricIso.alpha.hom.app (QD.obj RD) =
      e.toGeometricIso.alpha.hom.app (a.geometric.L.obj A) ≫
        i.geometric.L.map (s.geometric.L.map α) :=
    e.toGeometricIso.alpha.hom.naturality α
  have hm : s.geometric.L.map α ≫ QT'.map s.structureMap =
      m.toGeometricIso.alpha.hom.app A ≫ QT'.map M.structureMap := by
    have h := congrArg (fun z => QT'.map z) m.structureMap_compat
    have h' := (ringedComposite_underlyingStructureMap a s).symm.trans
      (h.symm.trans (Functor.map_comp _ _ _))
    exact h'
  refine (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) h₁ h₂).trans ?_)
  have hr : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Sheaf JT (Type w)} (r' : X₁ ⟶ X₂) (d : X₂ ⟶ X₃)
      (e₁ : X₃ ⟶ X₄) (e₂ : X₂ ⟶ X₅) (s₁ : X₅ ⟶ X₄) (s₂ : X₄ ⟶ X₆) (m₁ : X₅ ⟶ X₇) (m₂ : X₇ ⟶ X₆)
      (_ : d ≫ e₁ = e₂ ≫ s₁) (_ : s₁ ≫ s₂ = m₁ ≫ m₂),
      (r' ≫ d) ≫ e₁ ≫ s₂ = (r' ≫ e₂ ≫ m₁) ≫ m₂ := by
    intro X₁ X₂ X₃ X₄ X₅ X₆ X₇ r' d e₁ e₂ s₁ s₂ m₁ m₂ h h'
    rw [Category.assoc, reassoc_of% h, h', Category.assoc, Category.assoc]
  have hm' : i.geometric.L.map (s.geometric.L.map α) ≫ i.geometric.L.map (QT'.map s.structureMap) =
      i.geometric.L.map (m.toGeometricIso.alpha.hom.app A) ≫
        i.geometric.L.map (QT'.map M.structureMap) :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg (fun z => i.geometric.L.map z) hm).trans (Functor.map_comp _ _ _))
  refine (hr _ _ _ _ _ _ _ _ hn hm').trans ?_
  refine congrArg (· ≫ i.geometric.L.map (QT'.map M.structureMap)) ?_
  symm
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact Category.id_comp _

/-- For an isomorphism `e` from `c` to the composite of `h` and `i`, there is a map of sheaves of rings from
the inverse image along `c` to the inverse image along `i`, given on underlying sheaves of sets by `e`
followed by the pullback of the structure map of `h`. It is compatible with the structure maps. -/
theorem exists_compositeRingMap (h : RingedToposMorphism RW RT') (i : RingedToposMorphism RT' RT)
    (c : RingedToposMorphism RW RT) (e : RingedToposMorphism.Iso c (h.comp i)) :
    ∃ ρ : (ringedInverseImage c.geometric).obj RW ⟶ (ringedInverseImage i.geometric).obj RT',
      ρ ≫ i.structureMap = c.structureMap ∧
      (sheafCompose JT (forget CommRingCat.{w})).map ρ =
        e.toGeometricIso.alpha.hom.app ((sheafCompose JW (forget CommRingCat.{w})).obj RW) ≫
          i.geometric.L.map ((sheafCompose JT' (forget CommRingCat.{w})).map h.structureMap) := by
  let QT := sheafCompose JT (forget CommRingCat.{w})
  refine ⟨(inverseImageTwoMorphismComparison e.toGeometricIso).hom.app RW ≫
    (inverseImageCompositionComparison h.geometric i.geometric).hom.app RW ≫
      (ringedInverseImage i.geometric).map h.structureMap, ?_, ?_⟩
  · have h₁ := e.structureMap_compat
    rw [comp_structureMap] at h₁
    refine Eq.trans ?_ h₁
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · have h₂ : QT.map ((inverseImageTwoMorphismComparison e.toGeometricIso).hom.app RW) =
        e.toGeometricIso.alpha.hom.app ((sheafCompose JW (forget CommRingCat.{w})).obj RW) := by rfl
    have h₃ : QT.map ((ringedInverseImage i.geometric).map h.structureMap) =
        i.geometric.L.map ((sheafCompose JT' (forget CommRingCat.{w})).map h.structureMap) := by rfl
    refine (QT.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₂ ((QT.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (inverseImageCompositionComparison_underlying h i) h₃).trans ?_)))
    exact Category.id_comp _

/-- On underlying sheaves of sets, the structure map of `m` followed by the section given by a
retraction `a` of `δ` is the pullback along `δ` of the structure map of the composite of `m` and `a`. -/
theorem comp_structureSheafSection_underlying {CV : Type w} [SmallCategory CV]
    {JV : GrothendieckTopology CV} {RV : Sheaf JV CommRingCat.{w}} (m : RingedToposMorphism RV RW)
    (a : RingedToposMorphism RW RD) (δ : RingedToposMorphism RD RW)
    (r : RingedToposMorphism.Iso (a.comp δ) (RingedToposMorphism.id RW))
    (M : RingedToposMorphism RV RD) (c : RingedToposMorphism.Iso (m.comp a) M) :
    (sheafCompose JW (forget CommRingCat.{w})).map
        (m.structureMap ≫ (structureSheafSectionOfRingedRetraction a δ r).1) =
      ((Functor.rightUnitor m.geometric.L).symm ≪≫
        Functor.isoWhiskerLeft m.geometric.L r.toGeometricIso.alpha.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight c.toGeometricIso.alpha δ.geometric.L).hom.app
          ((sheafCompose JV (forget CommRingCat.{w})).obj RV) ≫
        δ.geometric.L.map ((sheafCompose JD (forget CommRingCat.{w})).map M.structureMap) := by
  let QV := sheafCompose JV (forget CommRingCat.{w})
  let QW := sheafCompose JW (forget CommRingCat.{w})
  let QD := sheafCompose JD (forget CommRingCat.{w})
  let A := QV.obj RV
  let β : m.geometric.L.obj A ⟶ QW.obj RW := QW.map m.structureMap
  have hn : β ≫ r.toGeometricIso.alpha.inv.app (QW.obj RW) =
      r.toGeometricIso.alpha.inv.app (m.geometric.L.obj A) ≫
        δ.geometric.L.map (a.geometric.L.map β) :=
    r.toGeometricIso.alpha.inv.naturality β
  have hm : a.geometric.L.map β ≫ QD.map a.structureMap =
      c.toGeometricIso.alpha.hom.app A ≫ QD.map M.structureMap := by
    have h := congrArg (fun z => QD.map z) c.structureMap_compat
    exact (ringedComposite_underlyingStructureMap m a).symm.trans
      (h.symm.trans (Functor.map_comp _ _ _))
  have hm' : δ.geometric.L.map (a.geometric.L.map β) ≫ δ.geometric.L.map (QD.map a.structureMap) =
      δ.geometric.L.map (c.toGeometricIso.alpha.hom.app A) ≫
        δ.geometric.L.map (QD.map M.structureMap) :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg (fun z => δ.geometric.L.map z) hm).trans (Functor.map_comp _ _ _))
  have hr : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ : Sheaf JW (Type w)} (b : X₁ ⟶ X₂) (r₁ : X₂ ⟶ X₃) (r₂ : X₁ ⟶ X₄)
      (b' : X₄ ⟶ X₃) (s : X₃ ⟶ X₅) (k : X₄ ⟶ X₆) (s' : X₆ ⟶ X₅) (_ : b ≫ r₁ = r₂ ≫ b')
      (_ : b' ≫ s = k ≫ s'), b ≫ r₁ ≫ s = (r₂ ≫ k) ≫ s' := by
    intro X₁ X₂ X₃ X₄ X₅ X₆ b r₁ r₂ b' s k s' h h'
    rw [reassoc_of% h, h', Category.assoc]
  refine (Functor.map_comp _ _ _).trans
    ((congrArg (β ≫ ·) (structureSheafSection_underlying a δ r)).trans ?_)
  refine (hr _ _ _ _ _ _ _ hn hm').trans ?_
  refine congrArg (· ≫ δ.geometric.L.map (QD.map M.structureMap)) ?_
  symm
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact Category.id_comp _

end HodgeAtoms.Stack
