module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass.cechPresheaf_coboundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocycleExtension

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

section CechAugment

variable {Y : Type} [TopologicalSpace Y]
variable (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
variable {ι : Type} (U : ι → Opens Y)
variable (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)

variable (hg : ∀ i j k,
  F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
    F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
  F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k))

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass.cechAugment"]
theorem cechAugment {Y : Type} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (U : ι → Opens Y)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (hg : ∀ i j k,
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
        F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k)) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let P := cechPresheaf F U g
    let hσ : ∀ σ : Fin 1 → ι, TopCat.Presheaf.cechOpen (X := TopCat.of Y) U σ = U (σ 0) := by
      intro σ
      unfold TopCat.Presheaf.cechOpen
      simp
    let u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U P 0 :=
      fun σ => (hσ σ) ▸ sigmaOfG F U g hg (σ 0)
    let t : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U (cechCocycleExtension F U g).X₂.obj 0 :=
      TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 0 u
    let s : (cechCocycleExtension F U g).X₃.obj.obj (op (⊤ : Opens (TopCat.of Y))) :=
      (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)) (ULift.up (1 : ℤ))
    TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (cechCocycleExtension F U g).g.hom 0 t =
      TopCat.Presheaf.cechAugment (X := TopCat.of Y) U (cechCocycleExtension F U g).X₃.obj (fun _ => le_top) s := by
  ext σ
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := cechPresheaf F U g
  let Q := (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let V := TopCat.Presheaf.cechOpen (X := TopCat.of Y) U σ
  let hσ : ∀ σ : Fin 1 → ι,
      TopCat.Presheaf.cechOpen (X := TopCat.of Y) U σ = U (σ 0) := by
    intro σ
    unfold TopCat.Presheaf.cechOpen
    simp
  let u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U P 0 :=
    fun σ => (hσ σ) ▸ sigmaOfG F U g hg (σ 0)
  change
    (cechCocycleExtension F U g).g.hom.app (op V)
        ((CategoryTheory.toSheafify J P).app (op V)
          (u σ)) =
      (cechCocycleExtension F U g).X₃.obj.map
          (homOfLE (TopCat.Presheaf.cechOpen_le U (fun _ => le_top) σ)).op
          ((CategoryTheory.constantSheafAdj J AddCommGrpCat Limits.isTerminalTop).unit.app
            (AddCommGrpCat.of (ULift.{0} ℤ)) (ULift.up 1))
  simp only [CategoryTheory.constantSheafAdj, CategoryTheory.constantSheaf,
    CategoryTheory.Adjunction.comp_unit_app, CategoryTheory.constantPresheafAdj_unit_app]
  change
    (CategoryTheory.sheafifyMap J (cechDegree F U g)).app (op V)
        ((CategoryTheory.toSheafify J P).app (op V)
          (u σ)) =
      (CategoryTheory.sheafify J Q).map
          (homOfLE (TopCat.Presheaf.cechOpen_le U (fun _ => le_top) σ)).op
          ((CategoryTheory.toSheafify J Q).app (op ⊤) (ULift.up 1))
  have hnat_app :
      (cechDegree F U g).app (op V) ≫
          (CategoryTheory.toSheafify J Q).app (op V) =
        (CategoryTheory.toSheafify J P).app (op V) ≫
          (CategoryTheory.sheafifyMap J (cechDegree F U g)).app (op V) := by
    simpa only [CategoryTheory.NatTrans.comp_app] using
      congrArg (fun η => η.app (op V))
      (CategoryTheory.toSheafify_naturality J (cechDegree F U g))
  have transport_degree {A B : Opens Y} (e : A = B) (x : P.obj (op B)) :
      (cechDegree F U g).app (op A) (e ▸ x) =
        (cechDegree F U g).app (op B) x := by
    cases e
    rfl
  have hdegree :
      (CategoryTheory.sheafifyMap J (cechDegree F U g)).app (op V)
          ((CategoryTheory.toSheafify J P).app (op V)
            (u σ)) =
        (CategoryTheory.toSheafify J Q).app (op V) (ULift.up 1) := by
    have h := congrArg (fun f => f (u σ)) hnat_app
    have hval : (cechDegree F U g).app (op V) (u σ) = ULift.up 1 := by
      calc
        (cechDegree F U g).app (op V) (u σ) =
            (cechDegree F U g).app (op (U (σ 0))) (sigmaOfG F U g hg (σ 0)) := by
          simpa [u] using (transport_degree (hσ σ) (sigmaOfG F U g hg (σ 0)))
        _ = ULift.up 1 := by simp [sigmaOfG]
    calc
      _ = (CategoryTheory.toSheafify J Q).app (op V)
            ((cechDegree F U g).app (op V) (u σ)) := by
          simpa only [ConcreteCategory.comp_apply] using h.symm
      _ = (CategoryTheory.toSheafify J Q).app (op V) (ULift.up 1) := by rw [hval]
  have hrestrict :
      (CategoryTheory.sheafify J Q).map
          (homOfLE (TopCat.Presheaf.cechOpen_le U (fun _ => le_top) σ)).op
          ((CategoryTheory.toSheafify J Q).app (op ⊤) (ULift.up 1)) =
        (CategoryTheory.toSheafify J Q).app (op V) (ULift.up 1) := by
    have h := congrArg (fun f => f (ULift.up 1))
      ((CategoryTheory.toSheafify J Q).naturality
        (homOfLE (TopCat.Presheaf.cechOpen_le U (fun _ => le_top) σ)).op)
    simpa [Q] using h.symm
  exact hdegree.trans hrestrict.symm

end CechAugment

end HodgeAtoms
