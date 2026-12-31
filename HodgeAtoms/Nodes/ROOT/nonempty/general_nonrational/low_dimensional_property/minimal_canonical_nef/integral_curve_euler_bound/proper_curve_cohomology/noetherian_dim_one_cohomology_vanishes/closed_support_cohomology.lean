module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology.closed_pushforward_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.closed_pushforward_stalks
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology"]
theorem HodgeAtoms.closed_support_cohomology {T : TopCat.{u}} (Y : Set T) (hY : IsClosed Y)
    (G : T.Sheaf AddCommGrpCat.{u})
    (hG : ∀ x : T, x ∉ Y → IsZero (Presheaf.stalk G.obj x)) (p : ℕ) :
    let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let F : (TopCat.of Y).Sheaf AddCommGrpCat.{u} :=
      (Sheaf.pullback AddCommGrpCat.{u} i).obj G
    let G' : T.Sheaf AddCommGrpCat.{u} := (Sheaf.pushforward AddCommGrpCat.{u} i).obj F
    letI : AddCommGroup (Sheaf.H.{u} G' p) := Abelian.Ext.instAddCommGroup
    letI : AddCommGroup (Sheaf.H.{u} G p) := Abelian.Ext.instAddCommGroup
    letI : AddCommGroup (Sheaf.H.{u} F p) := Abelian.Ext.instAddCommGroup
    Nonempty (Sheaf.H.{u} G p ≃+ Sheaf.H.{u} F p) := by
  intro i F G'
  let η := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G
  have hstalk : ∀ x : T, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) := by
    intro x
    by_cases hx : x ∈ Y
    · exact (HodgeAtoms.closed_pushforward_stalks Y hY G).1 ⟨x, hx⟩
    · exact (hG x hx).isIso
        ((HodgeAtoms.closed_pushforward_stalks Y hY G).2 x hx)
        ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)
  have hη : IsIso η :=
    @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
      AddCommGrpCat.{u} _ _ T _ _ _ _ _ _ _ _ G G' η hstalk
  let ηIso : G ≅ G' := asIso η
  let G₀ : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} := G
  let G'₀ : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} := G'
  let ηhom : G₀ ⟶ G'₀ := ηIso.hom
  let ηinv : G'₀ ⟶ G₀ := ηIso.inv
  have hcomp₁ : ηhom ≫ ηinv = 𝟙 G₀ := ηIso.hom_inv_id
  have hcomp₂ : ηinv ≫ ηhom = 𝟙 G'₀ := ηIso.inv_hom_id
  let groupG : AddCommGroup (Sheaf.H.{u} G p) := Abelian.Ext.instAddCommGroup
  let groupG' : AddCommGroup (Sheaf.H.{u} G' p) := Abelian.Ext.instAddCommGroup
  let groupF : AddCommGroup (Sheaf.H.{u} F p) := Abelian.Ext.instAddCommGroup
  let h := Sheaf.H.map (J := Opens.grothendieckTopology T) ηhom p
  let hinv := Sheaf.H.map (J := Opens.grothendieckTopology T) ηinv p
  have hleft : Function.LeftInverse hinv h := by
    intro x
    change Sheaf.H.map ηinv p (Sheaf.H.map ηhom p x) = x
    rw [← Sheaf.H.map_comp_apply (J := Opens.grothendieckTopology T) ηhom ηinv x]
    rw [hcomp₁]
    exact Sheaf.H.map_id_apply x
  have hright : Function.RightInverse hinv h := by
    intro x
    change Sheaf.H.map ηhom p (Sheaf.H.map ηinv p x) = x
    rw [← Sheaf.H.map_comp_apply (J := Opens.grothendieckTopology T) ηinv ηhom x]
    rw [hcomp₂]
    exact Sheaf.H.map_id_apply x
  have hb : Function.Bijective h := by
    constructor
    · exact hleft.injective
    · intro x
      exact ⟨hinv x, hright x⟩
  let e₁ : @AddEquiv (Sheaf.H.{u} G p) (Sheaf.H.{u} G' p)
      groupG.toAddCommMonoid.toAdd groupG'.toAddCommMonoid.toAdd :=
    @AddEquiv.ofBijective _ _ _ groupG.toAddCommMonoid.toAdd
      groupG'.toAddCommMonoid.toAdd _ _ h hb
  have hpush : Nonempty (@AddEquiv (Sheaf.H.{u} G' p) (Sheaf.H.{u} F p)
      groupG'.toAddCommMonoid.toAdd groupF.toAddCommMonoid.toAdd) :=
    HodgeAtoms.closed_pushforward_cohomology Y hY F p
  obtain ⟨e₂⟩ := hpush
  exact ⟨@AddEquiv.trans _ _ _ groupG.toAddCommMonoid.toAdd
    groupG'.toAddCommMonoid.toAdd groupF.toAddCommMonoid.toAdd e₁ e₂⟩
