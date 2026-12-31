module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import all HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom

/-! # Maps out of a trivial torsor -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem unit_whisker_free (U : Over S) :
    (G.X ◁ lift (toUnit U ≫ η[G.X]) (𝟙 U)) ≫ (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) =
      𝟙 (G.X ⊗ U) := by
  have h₁ : (G.X ◁ lift (toUnit U ≫ η[G.X]) (𝟙 U)) ≫ (α_ G.X G.X U).inv ≫ fst (G.X ⊗ G.X) U =
      lift (fst G.X U) (toUnit _ ≫ η[G.X]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, associator_inv_fst_fst, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc, lift_fst,
        lift_snd, ← Category.assoc, toUnit_unique (snd G.X U ≫ toUnit U) (toUnit _)]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, Category.id_comp, reassoc_of% h₁]
    exact MonObj.lift_comp_one_right _ _
  · rw [Category.assoc, Category.assoc, whiskerRight_snd, associator_inv_snd, whiskerLeft_snd_assoc,
      lift_snd, Category.comp_id, Category.id_comp]

/-- A torsor map out of a trivial torsor is determined by its map of bases and the image of the
unit section, which may be any section over that map. -/
@[blueprint "trivial_torsor_functor_hom_of_section"]
theorem trivialTorsorFunctor_existsUnique_hom
    (y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))) {U : Over S}
    (f : U ⟶ y.base) (s : U ⟶ ((torsorTotalSpace G).obj y).X) (hs : s ≫ y.fiber.π = f)
    (hb : ((trivialTorsorFunctor G).obj U).base = U) :
    ∃! g : (trivialTorsorFunctor G).obj U ⟶ y,
      g.base = eqToHom hb ≫ f ∧
        (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g).hom =
          eqToHom hb ≫ s := by
  rcases y with ⟨V, Q⟩
  change U ⟶ V at f
  change U ⟶ Q.E at s
  change s ≫ Q.π = f at hs
  let R : QuotientStackObj G.X (Over.mk (𝟙 S)) U := unitTrivialObj G U
  let Q' : QuotientStackObj G.X (Over.mk (𝟙 S)) U := QuotientStack.pullbackObj f Q
  let _ := Q'.isTorsor
  let s' : U ⟶ Q'.E := pullback.lift s (𝟙 U) (hs.trans (Category.id_comp _).symm)
  have hs' : s' ≫ Q'.π = 𝟙 U := pullback.lift_snd _ _ _
  let m : R ⟶ Q' :=
    { u := (fppfTorsorSectionTrivializationIso Q'.π s' hs').hom
      overT := fppfTorsorSectionTrivializationIso_hom_over Q'.π s' hs'
      isIso := inferInstance
      equivariant := fppfTorsorSectionTrivializationIso_isModHom Q'.π s' hs'
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  let g : (trivialTorsorFunctor G).obj U ⟶ ⟨V, Q⟩ := ⟨f, m⟩
  change ∃! g' : (trivialTorsorFunctor G).obj U ⟶ ⟨V, Q⟩,
    g'.base = 𝟙 U ≫ f ∧
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g').hom = 𝟙 U ≫ s
  rw [Category.id_comp, Category.id_comp]
  have hg : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map g).hom = s := by
    let _ := Q.act
    let _ := Q'.act
    have h₁ : ((torsorTotalSpace G).map g).hom = m.u ≫ pullback.fst Q.π f := rfl
    have h₂ : m.u = (G.X ◁ s') ≫ γ[G.X, Q'.E] :=
      fppfTorsorSectionTrivializationIso_hom Q'.π s' hs'
    have h₃ : γ[G.X, Q'.E] ≫ pullback.fst Q.π f = (G.X ◁ pullback.fst Q.π f) ≫ γ[G.X, Q.E] :=
      (torsorPullbackFst_isModHom G Q f).smul_hom
    have h₄ : s' ≫ pullback.fst Q.π f = s := pullback.lift_fst _ _ _
    have h₅ : ((torsorTotalSpace G).map g).hom = (G.X ◁ s) ≫ γ[G.X, Q.E] := by
      rw [h₁, h₂, Category.assoc, h₃]
      exact (whiskerLeft_comp_assoc G.X s' (pullback.fst Q.π f) γ[G.X, Q.E]).symm.trans
        (congrArg (fun t => (G.X ◁ t) ≫ γ[G.X, Q.E]) h₄)
    rw [h₅]
    change lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫ (G.X ◁ s) ≫ γ[G.X, Q.E] = s
    rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
    change (1 : U ⟶ G.X) • s = s
    exact one_smul _ _
  refine ⟨g, ⟨rfl, hg⟩, fun g' ⟨hb, hsec⟩ => ?_⟩
  refine torsorTotal_hom_ext G g' g hb ?_
  have key : ∀ k : (trivialTorsorFunctor G).obj U ⟶ ⟨V, Q⟩,
      ((torsorTotalSpace G).map k).hom =
        (G.X ◁ ((trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map k).hom)) ≫
          (show G.X ⊗ Q.E ⟶ Q.E from
            letI := Q.act
            γ[G.X, Q.E]) := by
    intro k
    let _ := Q.act
    let _ : ModObj G.X (G.X ⊗ U) := TauCeti.freeModObj G.X U
    let t : G.X ⊗ U ⟶ Q.E := ((torsorTotalSpace G).map k).hom
    have : IsModHom G.X t := ((torsorTotalSpace G).map k).isModHom
    have hsm : γ[G.X, G.X ⊗ U] ≫ t = (G.X ◁ t) ≫ γ[G.X, Q.E] := IsModHom.smul_hom
    have hfree : γ[G.X, G.X ⊗ U] = (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) := TauCeti.freeMod_smul _ _
    change t = (G.X ◁ (lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫ t)) ≫ γ[G.X, Q.E]
    rw [whiskerLeft_comp, Category.assoc, ← hsm, hfree]
    simp only [← Category.assoc]
    have := unit_whisker_free G U
    rw [← Category.assoc] at this
    rw [this, Category.id_comp]
  rw [key g', key g, hsec, hg]

end HodgeAtoms.Stack
