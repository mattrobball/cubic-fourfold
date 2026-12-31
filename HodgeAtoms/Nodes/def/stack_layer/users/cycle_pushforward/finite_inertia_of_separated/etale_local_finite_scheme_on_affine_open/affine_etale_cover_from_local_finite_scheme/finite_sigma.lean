module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme_representable.zariski_sheaf

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- If an algebraic space `F` over `E` has, over each member `W j` of a finite family of schemes
over `E`, a pullback represented by a scheme finite over `W j`, then its pullback to the disjoint
union `∐ W j` is represented by a scheme finite over `∐ W j`. -/
@[blueprint "finite_inertia_of_separated.affine_etale_cover_from_local_finite_scheme.finite_sigma"]
theorem finite_representative_sigma
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    {J : Type u} [Finite J] (W : J → Scheme.{u}) (w : ∀ j, W j ⟶ E)
    (hW : ∀ j, ∃ (Z : Scheme.{u}) (f : Z ⟶ W j)
      (iso : yoneda.obj Z ≅ pullback q (yoneda.map (w j))),
        IsFinite f ∧ iso.hom ≫ pullback.snd q (yoneda.map (w j)) = yoneda.map f) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ ∐ W)
      (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Sigma.desc w))),
        IsFinite f ∧ iso.hom ≫ pullback.snd q (yoneda.map (Sigma.desc w)) = yoneda.map f := by
  classical
  choose Z f e hfin hc using hW
  let w' : ∐ W ⟶ E := Sigma.desc w
  have hw : ∀ j, Sigma.ι W j ≫ w' = w j := fun j => Sigma.ι_comp_desc _ _
  -- the map from the pullback over `W j` to the pullback over `∐ W`
  let φ : ∀ j, pullback q (yoneda.map (w j)) ⟶ pullback q (yoneda.map w') := fun j =>
    pullback.lift (pullback.fst q (yoneda.map (w j)))
      (pullback.snd q (yoneda.map (w j)) ≫ yoneda.map (Sigma.ι W j))
      (by rw [pullback.condition, Category.assoc, ← Functor.map_comp, hw])
  have hφ : ∀ j, IsPullback (φ j) (pullback.snd q (yoneda.map (w j)))
      (pullback.snd q (yoneda.map w')) (yoneda.map (Sigma.ι W j)) := by
    intro j
    have big : IsPullback (φ j ≫ pullback.fst q (yoneda.map w'))
        (pullback.snd q (yoneda.map (w j))) q (yoneda.map (Sigma.ι W j) ≫ yoneda.map w') := by
      have e1 : φ j ≫ pullback.fst q (yoneda.map w') = pullback.fst q (yoneda.map (w j)) :=
        pullback.lift_fst _ _ _
      have e2 : yoneda.map (Sigma.ι W j) ≫ yoneda.map w' = yoneda.map (w j) := by
        rw [← Functor.map_comp, hw]
      rw [e1, e2]
      exact IsPullback.of_hasPullback _ _
    exact IsPullback.of_right big (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  let a : ∀ j, yoneda.obj (Z j) ⟶ pullback q (yoneda.map w') := fun j => (e j).hom ≫ φ j
  have hsq : ∀ j, IsPullback (a j) (yoneda.map (f j)) (pullback.snd q (yoneda.map w'))
      (yoneda.map (Sigma.ι W j)) := by
    intro j
    have h1 : IsPullback (e j).hom (yoneda.map (f j)) (pullback.snd q (yoneda.map (w j)))
        (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [hc j]⟩
    have h := h1.paste_horiz (hφ j)
    rw [Category.id_comp] at h
    exact h
  -- each chart is an open immersion of presheaves
  have hOpen : ∀ j, IsOpenImmersion.presheaf (a j) := by
    intro j
    have hι : IsOpenImmersion.presheaf (yoneda.map (Sigma.ι W j)) := by
      apply MorphismProperty.relative_map
      infer_instance
    let : MorphismProperty.IsStableUnderBaseChange IsOpenImmersion.presheaf :=
      MorphismProperty.relative_isStableUnderBaseChange (P := IsOpenImmersion) (F := yoneda)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (hsq j).flip hι
  -- the pullback is a Zariski sheaf
  have hZar : Presheaf.IsSheaf Scheme.zariskiTopology (pullback q (yoneda.map w')) := by
    refine ObjectProperty.prop_limit (P := Presheaf.IsSheaf Scheme.zariskiTopology (A := Type u))
      (cospan q (yoneda.map w')) ?_
    rintro (_ | _ | _)
    · exact (Scheme.zariskiTopology.yoneda.obj E).property
    · exact finite_scheme_of_affine_local_finite_scheme_representable_zariskiSheaf hF
    · exact (Scheme.zariskiTopology.yoneda.obj _).property
  -- the charts are jointly locally surjective
  have hLS : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc a) := by
    refine ⟨?_⟩
    intro T s
    let 𝒲 : (∐ W).OpenCover := sigmaOpenCover W
    let t : T ⟶ ∐ W := (pullback.snd q (yoneda.map w')).app (Opposite.op T) s
    let cover : T.OpenCover := 𝒲.pullback₁ t
    have hImage (i : cover.I₀) : Presheaf.imageSieve (Sigma.desc a) s (cover.f i) := by
      let j := cover.f i
      let k := 𝒲.pullbackHom t i
      let x := (pullback q (yoneda.map w')).map j.op s
      have hpb : j ≫ t = k ≫ Sigma.ι W i := by
        exact (𝒲.pullbackHom_map t i).symm
      have hBase : yonedaEquiv.symm x ≫ pullback.snd q (yoneda.map w') =
          yoneda.map k ≫ yoneda.map (Sigma.ι W i) := by
        apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
        rw [NatTrans.naturality_apply]
        exact hpb
      let m := (hsq i).lift (yonedaEquiv.symm x) (yoneda.map k) hBase
      have hm : m ≫ a i = yonedaEquiv.symm x := (hsq i).lift_fst _ _ _
      let z := yoneda.preimage m
      have hMor : yoneda.map z ≫ a i = yonedaEquiv.symm x := by
        rw [Functor.map_preimage]; exact hm
      have hx : (a i).app (Opposite.op (cover.X i)) z = x := by
        have h := congrArg yonedaEquiv hMor
        simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          Equiv.apply_symm_apply] using h
      let incl := Sigma.ι (fun j => yoneda.obj (Z j)) i
      have hDesc : incl ≫ Sigma.desc a = a i := Sigma.ι_comp_desc _ _
      refine ⟨incl.app (Opposite.op (cover.X i)) z, ?_⟩
      calc
        (Sigma.desc a).app (Opposite.op (cover.X i)) (incl.app (Opposite.op (cover.X i)) z) =
            (incl ≫ Sigma.desc a).app (Opposite.op (cover.X i)) z := by simp
        _ = (a i).app (Opposite.op (cover.X i)) z := by rw [hDesc]
        _ = x := hx
    refine Scheme.zariskiTopology.superset_covering ?_ cover.mem_grothendieckTopology
    intro V g hg
    rcases (Sieve.mem_ofArrows_iff (Y := cover.X) (f := cover.f) g).mp hg with
      ⟨i, h, rfl⟩
    exact (Presheaf.imageSieve (Sigma.desc a) s).downward_closed (hImage i) h
  let PZ : Sheaf Scheme.zariskiTopology (Type u) := ⟨_, hZar⟩
  have := hLS
  have hRep : PZ.obj.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable (F := PZ) (f := a) hOpen
  obtain ⟨X, ⟨rep⟩⟩ := hRep.has_representation
  let iso : yoneda.obj X ≅ pullback q (yoneda.map w') := rep.toIso
  let g : X ⟶ ∐ W := yoneda.preimage (iso.hom ≫ pullback.snd q (yoneda.map w'))
  have hg : yoneda.map g = iso.hom ≫ pullback.snd q (yoneda.map w') := yoneda.map_preimage _
  refine ⟨X, g, iso, ?_, hg.symm⟩
  -- finiteness, piece by piece
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) (sigmaOpenCover W) ?_
  intro j
  have H : IsPullback (yoneda.map (yoneda.preimage (a j ≫ iso.inv))) (yoneda.map (f j))
      (yoneda.map g) (yoneda.map (Sigma.ι W j)) := by
    have h2 : IsPullback iso.inv (pullback.snd q (yoneda.map w'))
        (iso.hom ≫ pullback.snd q (yoneda.map w')) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h := (hsq j).paste_horiz h2
    rw [Category.comp_id] at h
    rw [Functor.map_preimage, hg]
    exact h
  have sqX : IsPullback (yoneda.preimage (a j ≫ iso.inv)) (f j) g (Sigma.ι W j) :=
    IsPullback.of_map yoneda (yoneda.map_injective (by simpa using H.w)) H
  let e' := (IsPullback.of_hasPullback g (Sigma.ι W j)).isoIsPullback _ _ sqX
  have he' : e'.hom ≫ f j = pullback.snd g (Sigma.ι W j) :=
    IsPullback.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback _ _) sqX
  show IsFinite (pullback.snd g (Sigma.ι W j))
  rw [← he']
  have := hfin j
  infer_instance

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
