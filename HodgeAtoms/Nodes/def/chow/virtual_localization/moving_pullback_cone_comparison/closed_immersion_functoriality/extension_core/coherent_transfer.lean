module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_cone_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_cone
public section
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)}

/-- A comparison with termwise application carries all three maps of a
coherent square together, including the specified map on cones. -/
theorem transfer (h : CoherentConeMap f d a b c)
    {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := fun {A D : CochainComplex B ℤ} (φ : A ⟶ D) =>
      η.app (mappingCone φ) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso φ F)
    CoherentConeMap (R.map f) (R.map d)
      ((η.app K).inv ≫ G.map a ≫ (η.app X).hom)
      ((η.app L).inv ≫ G.map b ≫ (η.app Y).hom)
      ((e f).inv ≫ G.map c ≫ (e d).hom) := by
  intro R e
  have nat {U V : CochainComplex B ℤ} (m : U ⟶ V) :
      (η.app U).inv ≫ G.map (Q.map m) ≫ (η.app V).hom = Q.map (R.map m) :=
    (Iso.inv_comp_eq _).mpr (η.hom.naturality m)
  induction h with
  | @ofHomotopy K L X Y f d a b H =>
    obtain ⟨H', hH⟩ := coneSpecialization_transferCone F f d a b H
    have hc : (e f).inv ≫ G.map (Q.map (mappingCone.mapOfHomotopy H)) ≫ (e d).hom =
        Q.map (mappingCone.mapOfHomotopy H') := by
      dsimp only [e, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom]
      rw [Category.assoc, ← Category.assoc (G.map _), ← Category.assoc (η.app _).inv, nat,
        ← Q.map_comp (R.map _), hH, Q.map_comp, ← Category.assoc, ← Q.map_comp,
        Iso.inv_hom_id, Q.map_id, Category.id_comp]
    rw [nat, nat, hc]
    exact .ofHomotopy H'
  | comp _ _ ih ik =>
    simpa only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc] using ih.comp ik
  | @inv K L X Y f d a b c h _ _ _ ih =>
    have rev {U V U' V' : DerivedCategory B'} (i : U ≅ U') (j : V ≅ V') (m : U ⟶ V)
        [IsIso m] : CategoryTheory.inv (i.inv ≫ m ≫ j.hom) = j.inv ≫ CategoryTheory.inv m ≫ i.hom := by
      simp
    simpa only [rev, Functor.map_inv] using ih.inv

end HodgeAtoms.CoherentConeMap
