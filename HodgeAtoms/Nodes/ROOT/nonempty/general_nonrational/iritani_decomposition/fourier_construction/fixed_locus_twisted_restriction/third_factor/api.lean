module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_cokernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_pushout
public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false


/-- All third comparisons factor through the same functorial pushout
and its projection, with the variable part induced by a map of towers. -/
theorem bigJFixed_third_factor {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    let Y := towerStages a.hom b.hom
    let Z := presheafCotangentAugmentedStages b.hom
    ∃ (q : (towerTargetFunctor a.hom).obj (Under.mk b.hom) = towerTarget a.hom b.hom),
    let S := Z ⋙ Over.post (towerTargetFunctor a.hom) ⋙ Over.map (eqToHom q)
    ∃ (F : Over (towerTarget a.hom b.hom) ⥤ Over (Under.mk b.hom))
      (e : (cotangentTowerRow a b).X₃ ≅ (towerCochainFunctor R).obj
        ((Y ⋙ F) ⋙ augmentedDifferentials b.hom))
      (c : S ⋙ F ⟶ Z),
      ∀ r, IsCotangentTowerComparison a b r →
        ∃ f : Y ⟶ S, r = e.hom ≫ (towerCochainFunctor R).map
          (Functor.whiskerRight (Functor.whiskerRight f F ≫ c) (augmentedDifferentials b.hom)) := by
  intro Y Z
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Over.mapId_eq]
  intro S
  obtain ⟨F,i,hi,he',po⟩ := bigJFixed_tower_pushout a.hom b.hom
  let B := Y ⋙ F
  let ι := fun n => i (Y.obj n)
  obtain ⟨π,e,hπ,heπ⟩ := towerThirdCokernel a b B ι
    (fun θ => hi (Y.map θ)) (fun n => he' (Y.obj n)) (fun n => po (Y.obj n))
  have ii (n) : IsIso (i (S.obj n)) := by
    exact (po (S.obj n)).isIso_inl_of_isIso (inferInstanceAs (IsIso (𝟙 P.obj)))
  let j (n) : (Z.obj n) ⟶ (F.obj (S.obj n)) :=
    Over.homMk (Under.homMk (i (S.obj n)) (by
      have h := (po (S.obj n)).w
      change (Z.obj n).left.hom ≫ _ = 𝟙 P.obj ≫ _ at h
      exact h.trans (Category.id_comp _))) (he' (S.obj n) |> fun h => by
        apply Under.UnderMorphism.ext
        exact h)
  let d : Z ⟶ S ⋙ F := {
    app := j
    naturality := by
      intro n m θ
      ext1
      apply Under.UnderMorphism.ext
      exact hi (S.map θ) }
  have : IsIso d := by
    have : ∀ n, IsIso (d.app n) := by
      intro n
      have : IsIso ((Under.forget _).map (j n).left) := ii n
      have : IsIso ((Over.forget _).map (j n)) := isIso_of_reflects_iso (j n).left (Under.forget _)
      exact isIso_of_reflects_iso (j n) (Over.forget _)
    exact NatIso.isIso_of_isIso_app d
  refine ⟨F,e,inv d,?_⟩
  intro r hr
  obtain ⟨ψ,w,hn,he,hc,hw,hrw⟩ := hr
  let m (n) : (Y.obj n).left.right ⟶ (S.obj n).left.right :=
    Under.homMk (ψ n) (by
      rw [← Under.w (Y.obj n).left.hom, Category.assoc, hc,
        ← Category.assoc, Under.w (Y.obj n).hom.left]
      rfl)
  let t (n) : Y.obj n ⟶ S.obj n :=
    Over.homMk (Arrow.homMk (Y.obj n).hom.left (m n) (by
      apply Under.UnderMorphism.ext
      exact (hc n).symm)) (by
        apply Arrow.hom_ext
        · exact Category.comp_id _
        · apply Under.UnderMorphism.ext
          exact he n)
  let l : Y ⟶ S := {
    app := t
    naturality := by
      intro n m θ
      apply Over.OverMorphism.ext
      apply Arrow.hom_ext
      · exact (congrArg (fun k => k.left) (Over.w (Y.map θ))).trans (Category.comp_id _).symm
      · apply Under.UnderMorphism.ext
        exact hn θ }
  refine ⟨l,?_⟩
  let f := Functor.whiskerRight l F ≫ inv d
  have hf (n) : ι n ≫ (f.app n).left.right = ψ n := by
    change i (Y.obj n) ≫ (F.map (l.app n)).left.right ≫ ((inv d).app n).left.right = _
    rw [← Category.assoc, ← hi, Category.assoc]
    have h := congrArg (fun k => k.left.right) (asIso d |>.hom_inv_id_app n)
    exact (congrArg (fun k => ψ n ≫ k) h).trans (Category.comp_id _)
  let v := Functor.whiskerRight f (augmentedDifferentials b.hom)
  have hv : π ≫ v = w := by
    apply NatTrans.ext
    funext n
    apply augmentedModule_hom_ext ((towerRightAug a.hom b.hom).obj (Y.obj n))
    intro W x
    change (augmentedModuleMap (f.app n)).app W ((π.app n).app W (generator _ W x)) =
      (w.app n).app W (generator _ W x)
    rw [hπ, augmentedModuleMap_generator, hw]
    have hx := congrArg (fun m : (Y.obj n).left.right.right ⟶ (Z.obj n).left.right =>
      m.app W x) (hf n)
    exact congrArg (generator (Z.obj n) W) hx
  have heq : r = e.hom ≫ (towerCochainFunctor R).map v := by
    have : Epi (cotangentTowerRow a b).g := inferInstanceAs
      (Epi (cokernel.π ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom))))
    apply (cancel_epi (cotangentTowerRow a b).g).mp
    refine hrw.trans ?_
    change (towerCochainFunctor R).map w =
      (cotangentTowerRow a b).g ≫ e.hom ≫ (towerCochainFunctor R).map v
    exact (congrArg (fun k => (towerCochainFunctor R).map k) hv.symm).trans
      (((towerCochainFunctor R).map_comp π v).trans
        ((congrArg (fun k => k ≫ (towerCochainFunctor R).map v) heπ.symm).trans
          (Category.assoc _ _ _)))
  exact heq

end HodgeAtoms.Stack
