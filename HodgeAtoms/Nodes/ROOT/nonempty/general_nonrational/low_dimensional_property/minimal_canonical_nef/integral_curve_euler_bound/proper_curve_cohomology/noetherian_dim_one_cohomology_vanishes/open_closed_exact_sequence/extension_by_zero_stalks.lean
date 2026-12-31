module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

/-- Extension by zero and stalks. Let `W` be an open subset of a topological space `T` and `G` a
sheaf of abelian groups on `T`. Let `P` be the presheaf of abelian groups with `P(U) = G(U)` if
`U ⊆ W` and `P(U) = 0` otherwise; here `P(U)` is realized as the subgroup of `G(U)` equal to `G(U)`
if `U ⊆ W` and to `{0}` otherwise, with the restriction maps of `G` restricted to these subgroups
(the restriction of `G` if `U ⊆ W`, and the zero map otherwise). Let `ι₀ : P ⟶ G` be the inclusion
(the identity of `G(U)` when `U ⊆ W`, zero otherwise), let `j_!(G|_W)` be the sheafification of `P`,
and let `ι : j_!(G|_W) ⟶ G` be the morphism induced by `ι₀` through the universal property of
sheafification. Then (a) `ι` is an isomorphism on stalks at every `x ∈ W`, and (b) the stalk of
`j_!(G|_W)` at every `x ∉ W` is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.extension_by_zero_stalks"]
theorem HodgeAtoms.extension_by_zero_stalks {T : TopCat.{u}} (W : Opens T)
    (G : T.Sheaf AddCommGrpCat.{u}) :
    let sub : ∀ U : Opens T, AddSubgroup (G.obj.obj (op U)) := fun U =>
      @ite _ (U ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : T.Presheaf AddCommGrpCat.{u} :=
      { obj := fun U => AddCommGrpCat.of (sub U.unop)
        map := fun {U U'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((G.obj.map f).hom.comp (sub U.unop).subtype) (sub U'.unop)
            (fun x => by
              by_cases hUW : U.unop ≤ W
              · have hU'W : U'.unop ≤ W := f.unop.le.trans hUW
                simp [sub, hU'W]
              · have hx0 : (x : G.obj.obj U) = 0 := by
                  simpa [sub, hUW] using x.2
                simp [hx0]))
        map_id := fun U => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let ι₀ : P ⟶ G.obj :=
      { app := fun U => AddCommGrpCat.ofHom (sub U.unop).subtype
        naturality := fun U U' f => by
          ext x
          rfl }
    let ι : sheafify (Opens.grothendieckTopology T) P ⟶ G.obj :=
      sheafifyLift (Opens.grothendieckTopology T) ι₀ G.property
    (∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι)) ∧
    (∀ x : T, x ∉ W →
      IsZero (Presheaf.stalk (sheafify (Opens.grothendieckTopology T) P) x)) := by
  intro sub P ι₀ ι
  have hT : ∀ x : T, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology T) P)) :=
    fun x => Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  have hzero : ∀ x : T, x ∉ W → IsZero (Presheaf.stalk P x) := by
    intro x hx
    rw [IsZero.iff_id_eq_zero]
    apply Presheaf.stalk_hom_ext
    intro U hxU
    have hUW : ¬ U ≤ W := fun h => hx (h hxU)
    have hz : IsZero (P.obj (op U)) := by
      have h : sub U = ⊥ := by simp [sub, hUW]
      have : Subsingleton (sub U) := by
        rw [h]
        infer_instance
      exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (sub U))
    rw [Category.comp_id, comp_zero]
    exact hz.eq_of_src _ _
  have hiso : ∀ x : T, x ∈ W → IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι₀) := by
    intro x hx
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro a b hab
      obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_germ_eq P a
      obtain ⟨V, hV, t, rfl⟩ := Presheaf.exists_germ_eq P b
      rw [Presheaf.stalkFunctor_map_germ_apply, Presheaf.stalkFunctor_map_germ_apply] at hab
      obtain ⟨N, hN, iU, iV, h⟩ := Presheaf.germ_eq G.obj x hU hV _ _ hab
      rw [← Presheaf.germ_res_apply P iU x hN s, ← Presheaf.germ_res_apply P iV x hN t]
      congr 1
      exact Subtype.ext h
    · intro t
      obtain ⟨U, hU, g, rfl⟩ := Presheaf.exists_germ_eq G.obj t
      let s : P.obj (op (U ⊓ W)) :=
        ⟨(G.obj.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op).hom g, by
          simp [sub]⟩
      refine ⟨Presheaf.germ P (U ⊓ W) x ⟨hU, hx⟩ s, ?_⟩
      erw [Presheaf.stalkFunctor_map_germ_apply]
      exact Presheaf.germ_res_apply G.obj (homOfLE (inf_le_left : U ⊓ W ≤ U)) x ⟨hU, hx⟩ g
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h0 := hiso x hx
    have e : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (toSheafify (Opens.grothendieckTopology T) P) ≫
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι =
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι₀ := by
      refine ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _).symm.trans ?_
      congr 1
      exact toSheafify_sheafifyLift _ _ _
    have h1 := hT x
    rw [← e] at h0
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h0
  · exact IsZero.of_iso (hzero x hx) (asIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology T) P))).symm
