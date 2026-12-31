module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inclusion_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_total
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Push the centre into the ambient target before summing the degrees. -/
theorem bigJFixed_projected_total (F₀ Y : SmoothProjectiveComplexVariety)
    (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left]
    {l s m : ℕ} (u : Fin l ↪ Fin s) (k : Fin l → ℕ) (U : Over S)
    (G : MarkedMapObject Y.over.hom U.hom m) (v : ComplexPoint U)
    (γ : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (e : IntegralSingularHomology 2 (ComplexPoint F₀.over))
    (d : Fin l → IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let W := Fin.cons (α := fun _ : Fin (l+1) => Over S) F₀.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i₀ (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (l+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total),
    (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) →
    (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
      (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) →
    (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
      (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) →
    (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
      ∃! r : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ r = f j) →
    (degreeStableMapProperty F₀ (s+1) e).prop ⟨op U⟩ (P 0) →
    (∀ j, markedMapDescendedDegreeOpen Y.structureMap (k j+1) U (P j.succ) (d j) = ⊤) →
    markedMapDescendedDegreeOpen Y.structureMap m U G γ = ⊤ →
    (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i₀) e) +
      ∑ j, d j = γ := by
  intro W inc N P b base eq att univ h₀ hd hg
  let t₀ := pullback.map F₀.structureMap U.hom Y.structureMap U.hom i₀.left (𝟙 U.left) (𝟙 S)
    (by rw [Category.comp_id]; exact (Over.w i₀).symm) (by simp)
  let t := Fin.cons (α := fun j => pullback (W j).hom U.hom ⟶ pullback Y.structureMap U.hom)
    (pullback.map F₀.structureMap U.hom Y.structureMap U.hom i₀.left (𝟙 U.left) (𝟙 S)
      (by rw [Category.comp_id]; exact (Over.w i₀).symm) (by simp)) (fun _ => 𝟙 _)
  have ht (j) : t j ≫ pullback.snd _ _ = pullback.snd (W j).hom U.hom := by
    cases j using Fin.cases
    · change t₀ ≫ _ = pullback.snd F₀.structureMap U.hom
      simp [t₀]
    · exact Category.id_comp _
  have hf (j) : t j ≫ pullback.fst _ _ = pullback.fst (W j).hom U.hom ≫ (inc j).left := by
    cases j using Fin.cases
    · change t₀ ≫ _ = pullback.fst F₀.structureMap U.hom ≫ i₀.left
      simp [t₀]
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  let A : ∀ j, MarkedMapObject Y.structureMap U.hom (N j) :=
    fun j => ⟨⟨(P j).of.obj.postcomp (t j) (ht j),(P j).of.property⟩⟩
  let ds := Fin.cons (α := fun _ : Fin (l+1) => IntegralSingularHomology 2 (ComplexPoint Y.over))
    (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i₀) e) d
  have deg (j) : markedMapDescendedDegreeOpen Y.structureMap (N j) U (A j) (ds j) = ⊤ := by
    cases j using Fin.cases with
    | zero => exact degreeStableMapProperty_degree (bigJFixed_inclusion_degree F₀ Y i₀ _ e U (P 0) h₀)
    | succ j =>
      have a : A j.succ = P j.succ := by
        change (⟨⟨(P j.succ).of.obj.postcomp (𝟙 _) _,_⟩⟩ : MarkedMapObject Y.structureMap U.hom (k j+1)) = _
        simp only [PrestableMap.postcomp]
        have aux (f : (P j.succ).of.obj.curve.total ⟶ pullback Y.structureMap U.hom)
            (w : f ≫ pullback.snd _ _ = (P j.succ).of.obj.curve.toBase)
            (e : f = (P j.succ).of.obj.map) :
            (⟨⟨⟨(P j.succ).of.obj.curve,f,w⟩,(P j.succ).of.property⟩⟩ :
              MarkedMapObject Y.structureMap U.hom (k j+1)) = P j.succ := by
          subst f
          rfl
        exact aux _ _ (Category.comp_id _)
      rw [a]
      exact hd j
  have hm (j) : b j ≫ G.of.obj.map = (A j).of.obj.map := by
    apply pullback.hom_ext
    · change _ = ((P j).of.obj.map ≫ t j) ≫ _
      erw [Category.assoc,Category.assoc,hf,eq]
    · erw [Category.assoc,G.of.obj.w,base,(A j).of.obj.w]
      rfl
  let a : Fin l ↪ Fin (N 0) := ⟨fun j => (u j).castSucc,
    fun _ _ h => u.injective (Fin.castSucc_injective _ h)⟩
  let r : ∀ j : Fin l, Fin (N j.succ) := fun j => Fin.last (k j)
  have he (j) : (A 0).of.obj.ev (a j) = (A j.succ).of.obj.ev (r j) := by
    rw [← PrestableMap.marking_comp_map,← PrestableMap.marking_comp_map,← hm,← hm]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G.of.obj.map) (att j)).trans (Category.assoc _ _ _))
  have h := bigJFixed_star_total Y U (m := N) A a r he ds deg G b hm att univ v γ hg
  rw [Fin.sum_univ_succ] at h
  exact h
end HodgeAtoms
