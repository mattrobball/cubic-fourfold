module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_diff
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_transfer
import Other.Algebra.Homology.DerivedCategory.MappingConeConnectingNaturality
public section
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)}
universe w w'
theorem descent [IsGrothendieckAbelian.{w} B]
    {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
    [IsGrothendieckAbelian.{w'} B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B') [G.Additive]
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (full : ∀ U, Function.Bijective (fun t : U ⟶ Q.obj Y => G.map t)) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := fun {A D : CochainComplex B ℤ} (φ : A ⟶ D) =>
      η.app (mappingCone φ) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso φ F)
    ∀ (u : Q.obj (mappingCone (R.map f)) ⟶ Q.obj (mappingCone (R.map d))),
    CoherentConeMap (R.map f) (R.map d)
      ((η.app K).inv ≫ G.map a ≫ (η.app X).hom)
      ((η.app L).inv ≫ G.map b ≫ (η.app Y).hom) u →
    ∃ c, CoherentConeMap f d a b c ∧ (e f).inv ≫ G.map c ≫ (e d).hom = u := by
  intro R e u h
  have nat {U V : CochainComplex B ℤ} (m : U ⟶ V) :
      (η.app U).hom ≫ Q.map (R.map m) = G.map (Q.map m) ≫ (η.app V).hom :=
    (η.hom.naturality m).symm
  have w : Q.map f ≫ b = a ≫ Q.map d := by
    apply (full _).1
    have hw := congrArg ((η.app K).hom ≫ ·) h.comm
    dsimp only at hw ⊢
    rw [← Category.assoc, nat] at hw
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at hw
    rw [nat] at hw
    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (η.app Y).hom,
      Category.assoc, Category.assoc]
    exact hw
  obtain ⟨c,hc⟩ := exists_of_comm w
  have k := hc.transfer F G η
  let s := η.app (K⟦(1:ℤ)⟧) ≪≫ Q.mapIso ((R.commShiftIso (1:ℤ)).app K)
  have conn : G.map (Q.map (mappingCone.triangle f).mor₃) ≫ s.hom =
      (e f).hom ≫ Q.map (mappingCone.triangle (R.map f)).mor₃ := by
    dsimp only [s,e,Iso.trans_hom,Functor.mapIso_hom]
    rw [← Category.assoc, ← nat (show mappingCone f ⟶ K⟦(1:ℤ)⟧ from (mappingCone.triangle f).mor₃), Category.assoc, Category.assoc,
      ← Q.map_comp, ← Q.map_comp, mappingCone.mapHomologicalComplexIso_connecting]
    rfl
  have inc : G.map (Q.map (mappingCone.inr d)) ≫ (e d).hom =
      (η.app Y).hom ≫ Q.map (mappingCone.inr (R.map d)) := by
    dsimp only [e,Iso.trans_hom,Functor.mapIso_hom]
    rw [← Category.assoc, ← nat, Category.assoc, ← Q.map_comp, mappingCone.map_inr]
  obtain ⟨t, ht⟩ := h.diff k
  obtain ⟨t', ht'⟩ := (full _).2 (s.hom ≫ t ≫ (η.app Y).inv)
  refine ⟨_,hc.add t',?_⟩
  dsimp only at ht'
  rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, ht]
  congr 1
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, inc, ht',
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (G.map _),
    conn, Category.assoc, Iso.inv_hom_id_assoc]
end HodgeAtoms.CoherentConeMap
