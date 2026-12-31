module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Evaluation at aligned sections carries a modification along an equivariant
map to a comparison in the source fibre. The label calculation follows
the change of test in torusFixedStage_chartTransport. -/
theorem coherentEquivariantMap_at_aligned {S : Scheme.{u}}
    (G : Grp (Over S)) {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {P Q : Mod (Over S) G.X} (m : P ⟶ Q)
    (g : CoherentEquivariantMaps G A P) (f : CoherentEquivariantMaps G A Q)
    (φ : g ⟶ (coherentEquivariantMapsPrecomp G A m).obj f)
    {V U : Over S} (u : V ⟶ U) (r : V ⟶ P.X) (s : U ⟶ Q.X)
    (h : r ≫ m.hom = u ≫ s) (hV : IsGroupoid (F.obj ⟨op V⟩)) :
    Nonempty (coherentEquivariantMap_at G A P V r g ≅
      (F.map ⟨u.op⟩).toFunctor.obj (coherentEquivariantMap_at G A Q U s f)) := by
  have e : coherentEquivariantMap_at G A P V r g ⟶
      coherentEquivariantMap_at G A Q V (u ≫ s) f := by
    rw [← h]
    exact coherentEquivariantMap_at_map G A P V r φ
  have : IsIso e := IsGroupoid.all_isIso e
  refine ⟨asIso e ≪≫ Iso.symm ?_⟩
  obtain ⟨act, hr⟩ := A
  subst hr
  let _ := Q.mod
  let qU := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let qV := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op V)
  let pU : SchemeActionLabels G Q := ⟨qU, ⟨⟨s⟩⟩⟩
  let pV : SchemeActionLabels G Q := ⟨qV, ⟨⟨u ≫ s⟩⟩⟩
  let arr : pU ⟶ pV :=
    { base := (yonedaGrp.obj G).singleObjSection.toFunctor.map u.op
      fiber := ⟨by
        change (1 : V ⟶ G.X) • (u ≫ s) = u ≫ s
        exact one_smul _ _⟩ }
  let xU := f.val.obj pU
  let xV := f.val.obj pV
  let aU := coherentEquivariantMap_at G ⟨act, rfl⟩ Q U s f
  let aV := coherentEquivariantMap_at G ⟨act, rfl⟩ Q V (u ≫ s) f
  have hcast : ∀ {C₁ C₂ : Cat.{u, u + 1}} (h : C₁ = C₂) (z : C₁),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    intro C₁ C₂ h z
    subst h
    rfl
  have eU : xU.base = qU := Functor.congr_obj f.property pU
  have eV : xV.base = qV := Functor.congr_obj f.property pV
  have hxU : (⟨qU, aU⟩ : act.Grothendieck) = xU :=
    Pseudofunctor.Grothendieck.ext eU.symm (hcast _ _)
  have hxV : xV = (⟨qV, aV⟩ : act.Grothendieck) :=
    Pseudofunctor.Grothendieck.ext eV (hcast _ _).symm
  let ψ : (⟨qU, aU⟩ : act.Grothendieck) ⟶ ⟨qV, aV⟩ :=
    eqToHom hxU ≫ f.val.map arr ≫ eqToHom hxV
  have hbase : ψ.base = (yonedaGrp.obj G).singleObjSection.toFunctor.map u.op := by
    have hfp : f.val ⋙ Pseudofunctor.Grothendieck.forget act =
        Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) :=
      f.property
    have hfγ := Functor.congr_hom hfp arr
    change (f.val.map arr).base = eqToHom _ ≫ arr.base ≫ eqToHom _ at hfγ
    have hconj := groth_conj_base hxU (f.val.map arr) hxV
    rw [hfγ] at hconj
    have hcc : ∀ {a b a' b' : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
        (h1 : a = a') (h2 : a' = a) (h3 : b = b') (h4 : b' = b) (m : a ⟶ b),
        eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 = m := by
      intro a b a' b' h1 h2 h3 h4 m
      subst h1 h3
      simp
    exact hconj.trans (hcc _ _ _ _ arr.base)
  let homU : (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp act).map
      ⟨u.op⟩).toFunctor.obj aU ⟶ aV :=
    eqToHom (by rw [hbase]; rfl) ≫ ψ.fiber
  have : IsIso homU := IsGroupoid.all_isIso homU
  exact asIso homU

end HodgeAtoms.Stack
