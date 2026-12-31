module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.field_embeddings_transcendental_blocks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.residue_lift_algebraic_fieldRange

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If `F` is a presheaf on schemes over `S` with an étale presentation `π`, and the fibre of
`F` over every algebraically closed field point of `S` is finite, then at every point `x` of
the chart scheme the residue field `κ(x)` is algebraic over `κ(f x)`, where `f` is the
composite of the chart with `F`'s structure map to `S`. -/
@[blueprint "def.stack_layer.users.dm_realization.chart_residueField_isAlgebraic_of_finite_geometricFibres"]
theorem etalePresentation_residueField_isAlgebraic_of_finite_geometricFibres
    {S : Scheme.{0}} {F : TauCeti.AlgebraicGeometry.SchemePresheaf.{0}}
    (q : F ⟶ yoneda.obj S) (π : HodgeAtoms.Stack.EtalePresentation F)
    (f : π.U ⟶ S) (hf : π.a ≫ q = yoneda.map f)
    (hfin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (CommRingCat.of Ω) ⟶ S),
      Finite { y : F.obj (op (Spec (CommRingCat.of Ω))) //
        q.app _ y = (yoneda.map t).app _ (𝟙 _) })
    (x : π.U) :
    letI : Algebra ↥(S.residueField (f x)) ↥(π.U.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsAlgebraic ↥(S.residueField (f x)) ↥(π.U.residueField x) := by
  letI : Algebra ↥(S.residueField (f x)) ↥(π.U.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  by_contra hnot
  obtain ⟨Ω, hFieldΩ, hAlgΩ, hAlgClosedΩ, b, hb⟩ :=
    HodgeAtoms.field_embeddings_transcendental_blocks hnot
  letI : Field Ω := hFieldΩ
  letI : Algebra ↥(S.residueField (f x)) Ω := hAlgΩ
  letI : IsAlgClosed Ω := hAlgClosedΩ
  -- The lifts of `x` to `U` from `Spec Ω` given by the embeddings `b i`.
  let β : ℕ → (Spec (CommRingCat.of Ω) ⟶ π.U) := fun i =>
    Spec.map (CommRingCat.ofHom (b i).toRingHom) ≫ π.U.fromSpecResidueField x
  have hβdef : ∀ i, β i =
      Spec.map (CommRingCat.ofHom (b i).toRingHom) ≫ π.U.fromSpecResidueField x :=
    fun i => rfl
  -- Every lift composes with `f` to the same map `t : Spec Ω ⟶ S`.
  have hβf : ∀ i, β i ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField (f x)) Ω)) ≫
        S.fromSpecResidueField (f x) := by
    intro i
    have hstep : β i ≫ f =
        Spec.map (f.residueFieldMap x ≫ CommRingCat.ofHom (b i).toRingHom) ≫
          S.fromSpecResidueField (f x) := by
      rw [hβdef i, Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
        ← Spec.map_comp]
      rfl
    rw [hstep]
    congr 2
    ext c
    exact (b i).commutes c
  set t : Spec (CommRingCat.of Ω) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField (f x)) Ω)) ≫
      S.fromSpecResidueField (f x) with htdef
  -- The images of the lifts in `F` all lie in the fibre over `t`.
  have hy : ∀ i, q.app _ (π.a.app _ (β i)) = (yoneda.map t).app _ (𝟙 _) := by
    intro i
    have h1 : q.app _ (π.a.app _ (β i)) = (yoneda.map f).app _ (β i) := by
      rw [← hf]
      rfl
    rw [h1]
    have h2 : (yoneda.map f).app _ (β i) = β i ≫ f := by
      simp only [CategoryTheory.yoneda_map_app]
      rfl
    have htapp : (yoneda.map t).app _ (𝟙 _) = t := by
      simp only [CategoryTheory.yoneda_map_app]
      exact Category.id_comp t
    rw [h2, hβf i, htapp]
  haveI := hfin Ω t
  obtain ⟨i, j, hij, hijeq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨π.a.app _ (β i), hy i⟩ :
      { y : F.obj (op (Spec (CommRingCat.of Ω))) //
        q.app _ y = (yoneda.map t).app _ (𝟙 _) }))
  have hyeq : π.a.app _ (β i) = π.a.app _ (β j) := congrArg Subtype.val hijeq
  obtain ⟨z, hz⟩ := hb hij
  -- The two lifts give a point of the representing scheme `U ×_F U`.
  have hnat : yoneda.map (β i) ≫ π.a = yoneda.map (β j) ≫ π.a := by
    apply CategoryTheory.yonedaEquiv.injective
    simp only [CategoryTheory.yonedaEquiv_apply, NatTrans.comp_app,
      CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp]
    exact hyeq
  set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
  set r : Spec (CommRingCat.of Ω) ⟶ hr.pullback π.a := hr.lift' (β i) (β j) hnat with hr_tdef
  have hr₁ : r ≫ hr.fst' π.a = β i := hr.lift'_fst (β i) (β j) hnat
  have hr₂ : r ≫ hr.snd π.a = β j := hr.lift'_snd (β i) (β j) hnat
  haveI : Etale (hr.snd π.a) := π.isEtaleAtlas.etale_snd π.a
  have hp : r ≫ hr.fst' π.a =
      Spec.map (CommRingCat.ofHom (b i).toRingHom) ≫ π.U.fromSpecResidueField x := by
    rw [hr₁, hβdef i]
  have hq : r ≫ hr.snd π.a =
      Spec.map (CommRingCat.ofHom (b j).toRingHom) ≫ π.U.fromSpecResidueField x := by
    rw [hr₂, hβdef j]
  have halg := HodgeAtoms.residue_lift_algebraic_fieldRange (b i) (b j)
    (hr.fst' π.a) (hr.snd π.a) r hp hq z
  exact hz halg

end HodgeAtoms
