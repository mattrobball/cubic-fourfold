module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_comparison.api
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory

/-- A conjugated action in chart coordinates intertwines on the original object. -/
theorem fixedEvaluationChart_conjugate {C : Type*} [Category* C] {A B V : C}
    (k : A ≅ B) (e : B ≅ V) (a : A ⟶ A) (l : V ⟶ V)
    (h : (k.inv ≫ a ≫ k.hom) ≫ e.hom = e.hom ≫ l) :
    a ≫ (k ≪≫ e).hom = (k ≪≫ e).hom ≫ l := by
  simpa only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc] using
    congrArg (fun x => k.hom ≫ x) h

/-- To realize the specialized action on the fixed chart it suffices to
recognize it by the differentials of a family of equivariant evaluations. -/
theorem fixedEvaluationActionComparison
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (V : D.scheme.Modules) (L : V ⟶ V)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (Y : Over SpecC) [ModObj (Torus).X Y]
    {Idx : Type} (i : Idx → (D.over ⟶ Y))
    (f : Idx → StackInGroupoids.Hom X.X (schemeStack Y.left))
    (hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left) :
    let G := (Torus).X
    let P : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
    let p : StackInGroupoids.Hom P.X X.X := groupSchemeActionProjectionPseudofunctor G X
    (∀ m, ∃ v : StackInGroupoids.Hom P.X (schemeStack (G ⊗ Y).left),
      v.vcomp (schemeStackMap (fst G Y).left) = P.toBase ∧
      p.vcomp (f m) = v.vcomp (schemeStackMap (snd G Y).left) ∧
      act.smul.vcomp (f m) = v.vcomp (schemeStackMap γ[G, Y].left)) →
    let hS := schemeStack_isDeligneMumford SpecC
    let hY := schemeStack_isDeligneMumford Y.left
    let hD := schemeStack_isDeligneMumford D.scheme
    let y := schemeStackMap Y.hom
    let g := schemeStackMap ((toUnit Y ≫ s) • (𝟙 Y)).left
    let z := fun m => schemeStackMap (i m).left
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hX X.toBase
    let H := dmModulePullback w.left hF.1 hD
    let N := (dmModulePullback inc.left hX hF.1).obj B
    ∀ (df : ∀ m, (dmModulePullback (f m) hY hX).obj A ⟶ B)
      (dG : (dmModulePullback g hY hY).obj A ≅ A) (ha : ∀ m, z m = (z m).vcomp g),
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hX y X.toBase (f m) (df m)) →
      DmRelativeDifferentialOnSections hS hY hS hY y y g dG.hom →
    let φ := fun m => (dmModulePullbackCongr hY hD (ha m)).hom.app A ≫
      (dmModulePullbackComp (z m) g hD hY hY).inv.app A ≫
      (dmModulePullback (z m) hY hD).map dG.hom
    let ρ := fun m => ((dmModulePullbackComp w.left (inc.left.vcomp (f m)) hD hF.1 hY).app A ≪≫
      (dmModulePullbackCongr hY hD (hi m)).app A).inv
    let δ := fun m => H.map ((dmModulePullbackComp inc.left (f m) hF.1 hX hY).inv.app A ≫
          (dmModulePullback inc.left hX hF.1).map (df m))
    (∀ α : H.obj N ⟶ H.obj N, (∀ m, φ m ≫ ρ m ≫ δ m ≫ α = ρ m ≫ δ m) →
      ∃ e : H.obj N ≅ (normalChartEtaleModule D.scheme).obj V,
        α ≫ e.hom = e.hom ≫ (normalChartEtaleModule D.scheme).map L) →
    bigJFixedActionComparison F hF X hX act hTX inc D w V L s := by
  intro G P p hv hS hY hD y g z A B H N df dG ha hdf hdG φ ρ δ recognize
  refine (fixedEvaluationSection D X F inc w s).elim ?_
  intro u h
  have hw := h.2.1
  unfold bigJFixedActionComparison
  intro G' T Z W P' Ω Ω' p' q B' hP hT j N' d e hd he c ac U H' M L'
  let R := dmModulePullback u hP hD
  let k := dmModulePullbackComp u q hD hP hF.1 ≪≫ dmModulePullbackCongr hF.1 hD hw
  let α := k.inv.app N ≫ R.map L'.hom ≫ k.hom.app N
  have test (m : Idx) : φ m ≫ ρ m ≫ δ m ≫ α = ρ m ≫ δ m := by
    refine (hv m).elim ?_
    intro v hvv
    have ht := fixedMarkedEvaluationChart (Torus).X Y D.over s (i m) (M := X) (P := P)
        hF.1 hX hP hTX inc.left p act.smul q j (f m) v hvv.1 hvv.2.1 hvv.2.2 c B'.smul
        (trivialDmStackGroupAction_smul_eq_proj T F) ac w.left u hw h.2.2.1 (hi m) h.2.2.2
        (df m) d e dG (ha m) (hdf m) hd he hdG
    exact ht
  refine (recognize α test).elim ?_
  intro E hE
  exact ⟨u, E, k, h.1, fixedEvaluationChart_conjugate (k.app N) E (R.map L'.hom)
    ((normalChartEtaleModule D.scheme).map L) hE⟩

end HodgeAtoms
