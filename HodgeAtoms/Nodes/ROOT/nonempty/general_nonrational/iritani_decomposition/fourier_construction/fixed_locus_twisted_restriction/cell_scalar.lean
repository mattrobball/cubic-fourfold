module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_twist_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_scalar
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))

local notation "P" => stackFiniteLocallyFree_pullback

/-- A vertical arrow trivial under the first projection acts on a twist by the scalar
of the second factor. -/
theorem bigJFixed_vertical_twist_scalar {A D C : StackOver S} (π : StackOver.Hom A D)
    (ρ : StackOver.Hom A C) (E : StackFiniteLocallyFreeModule D.X)
    (L : StackFiniteLocallyFreeModule C.X) (U : Scheme.{0})
    (t : StackInGroupoids.Hom D.X A.X) (b : D.X.toSchPseudofunctor.obj ⟨op U⟩)
    (m : (t.app ⟨op U⟩).toFunctor.obj b ⟶ (t.app ⟨op U⟩).toFunctor.obj b)
    (hπ : let z : A.X.toSchPseudofunctor.CoGrothendieck := ⟨U, (t.app ⟨op U⟩).toFunctor.obj b⟩
          let a : z ⟶ z := (Pseudofunctor.CoGrothendieck.ι _ U).map m
          (Pseudofunctor.CoGrothendieck.map π.left).map a = 𝟙 _)
    (v : U ⟶ S) (r : Γ((Over.mk v).left, ⊤))
    (hρ : let q : StackInGroupoids.Hom A.X C.X := ρ.left
          ∃ hb, bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map q).map
      ((Pseudofunctor.CoGrothendieck.ι _ U).map m)) hb r) :
    let p : StackInGroupoids.Hom A.X D.X := π.left
    let q : StackInGroupoids.Hom A.X C.X := ρ.left
    ∃ hb, bigJFixed_scalar_action (stackFiniteLocallyFree_tensor (P p E) (P q L))
      ((Pseudofunctor.CoGrothendieck.ι _ U).map m) hb r := by
  have hid {A : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule A)
      {z : A.toSchPseudofunctor.CoGrothendieck} (m : z ⟶ z) (hm : m.base = 𝟙 _)
      (h : m = 𝟙 _) : bigJFixed_scalar_action E m hm 1 := by
    subst m
    unfold bigJFixed_scalar_action
    rw [Scheme.Modules.globalSectionsSmul_one]
    exact (Category.comp_id _).symm
  intro p q
  obtain ⟨_, h⟩ := hρ
  let a := (Pseudofunctor.CoGrothendieck.ι _ U).map m
  exact ⟨rfl, bigJFixed_twist_scalar _ _ a rfl r
    (bigJFixed_pull_scalar p E a rfl 1
      (hid E ((Pseudofunctor.CoGrothendieck.map p).map a) rfl hπ))
    (bigJFixed_pull_scalar q L a rfl r h)⟩

attribute [local instance high] instIsNoetherianRingOfIsArtinianRing FiniteDimensional.finiteDimensional_self

/-- On a base bundle twisted by a character, the labelled cell acts by the
character evaluated at the inverse group point. -/
theorem bigJFixed_cell_scalar
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (w : StackActionQuotientLabelledCellWitness
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (B : StackFiniteLocallyFreeModule (OnBase F).X)
    (split : G ≅ splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1)))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b)
    (x : V ⟶ Spec (CommRingCat.of k)) (hx : Over.mk x = b.1.base) :
    let p : StackInGroupoids.Hom
        (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X
        (OnBase F).X := (trivialActionQuotientProjection G F desc hd).left
    let q : StackInGroupoids.Hom
        (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X
        (quotientStackOver (G).X (Over.mk (𝟙 S))).X :=
      (stackActionQuotientForget G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    let g : b.1.base ⟶ (G).X := (((yonedaGrp.map e.hom).app (op b.1.base)).hom
      (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹
    ∃ hb, bigJFixed_scalar_action (stackFiniteLocallyFree_tensor (P p B)
      (P q (torusCharacterLine split χ)))
      ((Pseudofunctor.CoGrothendieck.ι _ V).map (labelledCellArrow F T e w V b a i)) hb
      (charUnit split χ (eqToHom hx ≫ g)).val := by
  have hp := trivialActionQuotientProjection_labelledCell G F T e w desc hd V b a i
    (labelledCellArrow F T e w V b a i) (labelledCellArrow_eq F T e w V b a i)
  have ht := bigJFixed_vertical_twist_scalar (k := k)
    (trivialActionQuotientProjection G F desc hd)
    (stackActionQuotientForget G F (trivialCoherentAction (yonedaGrp.obj G) F.val))
    B (torusCharacterLine split χ) V
    (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    b (labelledCellArrow F T e w V b a i)
  have ht' := by with_reducible exact ht hp
  let g : b.1.base ⟶ (G).X := (((yonedaGrp.map e.hom).app (op b.1.base)).hom
    (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹
  have hq := stackActionQuotientForget_labelledCell_scalar F T e w split χ V b a i x hx
  let r := (charUnit split χ (eqToHom hx ≫ g)).val
  with_reducible exact ht' x r hq

end HodgeAtoms
