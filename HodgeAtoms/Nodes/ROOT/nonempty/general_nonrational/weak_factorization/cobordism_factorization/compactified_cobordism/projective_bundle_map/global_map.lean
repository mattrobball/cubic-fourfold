module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs

universe u

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-!
This is the gluing statement used by the projective-bundle map.  For every
affine pair over `f`, the supplied semilinear chart map is constrained on every
section by the pullback-pushforward unit followed by `φ`.  The overlap hypothesis
asserts equality after pullback to the entire scheme-theoretic overlap of every
pair of affine source chart domains.  Under these conditions there is a unique
global morphism over `f` whose restriction on each affine chart is the specified
`affineProjectiveBundle.mapHom`.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.global_map"]
theorem existsUnique_projectiveBundleMap_canonical
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (F : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : ((Scheme.Modules.pullback f).obj E) ⟶ F) [Epi φ]
    (chartMap : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(F, (V : Y.Opens)))
    (chartMap_spec : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) (s : Γ(E, (U : X.Opens))),
      chartMap U V hVU s =
        (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
            (U : X.Opens) s)))
    (chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(Y, V₁))
            (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(Y, V₂))
            (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩)) :
    ∃! g : F.projectiveBundle ⟶ E.projectiveBundle,
      (g ≫ E.projectiveBundleπ = F.projectiveBundleπ ≫ f) ∧
      (∀ (U : X.affineOpens) (V : Y.affineOpens)
          (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
        ∃ hspan : Submodule.span (Γ(Y, (V : Y.Opens)))
            (Set.range (chartMap U V hVU)) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor V ≫ g =
            affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
                (chartMap U V hVU) hspan ≫
              colimit.ι (projectiveBundleGluingData E).functor U) := by
  let _ := chartMap_spec
  -- A repeated chart in the overlap hypothesis is the spanning hypothesis.
  have hspan (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
      Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range (chartMap U V hVU)) = ⊤ := by
    obtain ⟨hspan₁, hspan₂, -⟩ :=
      chartMap_agrees_on_overlaps (U : X.Opens) U U.2 U.2 (V : Y.Opens) V V.2 V.2 hVU hVU
    exact hspan₁
  -- Source charts that sit over some affine of `X`. Their projective-bundle charts cover `P(F)`.
  let Good : Type _ :=
    {V : Y.affineOpens // ∃ U : X.affineOpens, (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)}
  let chosenU : Good → X.affineOpens := fun i => Classical.choose i.2
  have chosenU_spec (i : Good) : (i.1 : Y.Opens) ≤ f ⁻¹ᵁ (chosenU i : X.Opens) :=
    Classical.choose_spec i.2
  let chartOver (i : Good) : (projectiveBundleFunctor F).obj i.1 ⟶ E.projectiveBundle :=
    affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
            (f.app (chosenU i : X.Opens)).hom))
        (chartMap (chosenU i) i.1 (chosenU_spec i))
        (hspan (chosenU i) i.1 (chosenU_spec i)) ≫
      colimit.ι (projectiveBundleGluingData E).functor (chosenU i)
  let 𝒰 : OpenCover F.projectiveBundle :=
    { I₀ := Good
      X := fun i => (projectiveBundleFunctor F).obj i.1
      f := fun i => colimit.ι (projectiveBundleGluingData F).functor i.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => (projectiveBundleGluingData F).cover.map_prop i.1⟩
        obtain ⟨U, hUaff, hfxU, -⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
            (TopologicalSpace.Opens.mem_top (f (F.projectiveBundleπ x)))
        obtain ⟨V, hVaff, hxV, hVU⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
            (show F.projectiveBundleπ x ∈ f ⁻¹ᵁ U from hfxU)
        refine ⟨⟨⟨V, hVaff⟩, ⟨⟨U, hUaff⟩, hVU⟩⟩, ?_⟩
        have hxrange : x ∈ (projectiveBundleGluingData F).toBase ⁻¹'
            Set.range (Y.directedAffineCover.f ⟨V, hVaff⟩) :=
          ⟨⟨F.projectiveBundleπ x, hxV⟩, rfl⟩
        rwa [(projectiveBundleGluingData F).preimage_toBase_eq_range_ι ⟨V, hVaff⟩] at hxrange }
  have mapHom_irrel {U : X.affineOpens} {V : Y.affineOpens}
      {hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)}
      (hs hs' :
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range (chartMap U V hVU)) = ⊤) :
      affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
          (chartMap U V hVU) hs =
        affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
          (chartMap U V hVU) hs' :=
    congrArg
      (affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
        (chartMap U V hVU))
      (Subsingleton.elim hs hs')
  have hcompat : ∀ i j : 𝒰.I₀,
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ chartOver i =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ chartOver j := by
    intro i j
    obtain ⟨hs1, hs2, heq⟩ :=
      chartMap_agrees_on_overlaps (chosenU i : X.Opens) (chosenU j : X.Opens)
        (chosenU i).2 (chosenU j).2 (i.1 : Y.Opens) (j.1 : Y.Opens)
        (i.1).2 (j.1).2 (chosenU_spec i) (chosenU_spec j)
    have h1 : chartOver i =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                (f.app (chosenU i : X.Opens)).hom))
            (chartMap (chosenU i) i.1 (chosenU_spec i)) hs1 ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU i) := by
      dsimp only [chartOver]
      exact congrArg
        (fun hs =>
          affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                  (f.app (chosenU i : X.Opens)).hom))
              (chartMap (chosenU i) i.1 (chosenU_spec i)) hs ≫
            colimit.ι (projectiveBundleGluingData E).functor (chosenU i))
        (Subsingleton.elim _ hs1)
    have h2 : chartOver j =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec j)).op).hom.comp
                (f.app (chosenU j : X.Opens)).hom))
            (chartMap (chosenU j) j.1 (chosenU_spec j)) hs2 ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU j) := by
      dsimp only [chartOver]
      exact congrArg
        (fun hs =>
          affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE (chosenU_spec j)).op).hom.comp
                  (f.app (chosenU j : X.Opens)).hom))
              (chartMap (chosenU j) j.1 (chosenU_spec j)) hs ≫
            colimit.ι (projectiveBundleGluingData E).functor (chosenU j))
        (Subsingleton.elim _ hs2)
    dsimp only [𝒰] at heq ⊢
    rw [h1, h2]
    exact heq
  let g : F.projectiveBundle ⟶ E.projectiveBundle := 𝒰.glueMorphisms chartOver hcompat
  have hgπ : g ≫ E.projectiveBundleπ = F.projectiveBundleπ ≫ f := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    let U := chosenU i
    let V := i.1
    let hVU := chosenU_spec i
    let ψ : Γ(X, (U : X.Opens)) ⟶ Γ(Y, (V : Y.Opens)) :=
      CommRingCat.ofHom
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)
    have hψ : ψ = f.appLE (U : X.Opens) (V : Y.Opens) hVU := rfl
    have hglue : 𝒰.f i ≫ g = chartOver i := 𝒰.ι_glueMorphisms chartOver hcompat i
    have step1 : 𝒰.f i ≫ g ≫ E.projectiveBundleπ =
        (affineProjectiveBundle.mapHom ψ (chartMap U V hVU) (hspan U V hVU) ≫
          colimit.ι (projectiveBundleGluingData E).functor U) ≫
        (projectiveBundleGluingData E).toBase := by
      rw [← Category.assoc, hglue]; rfl
    have step2 :
        (affineProjectiveBundle.mapHom ψ (chartMap U V hVU) (hspan U V hVU) ≫
          colimit.ι (projectiveBundleGluingData E).functor U) ≫
        (projectiveBundleGluingData E).toBase =
        affineProjectiveBundle.mapHom ψ (chartMap U V hVU) (hspan U V hVU) ≫
          (affineProjectiveBundle.π Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)) ≫
            U.2.fromSpec) := by
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg
        (affineProjectiveBundle.mapHom ψ (chartMap U V hVU) (hspan U V hVU) ≫ ·)
        (((projectiveBundleGluingData E).ι_toBase U).trans (Category.assoc _ _ _))
    have step3 :
        affineProjectiveBundle.mapHom ψ (chartMap U V hVU) (hspan U V hVU) ≫
          (affineProjectiveBundle.π Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)) ≫
            U.2.fromSpec) =
        affineProjectiveBundle.π Γ(Y, (V : Y.Opens)) Γ(F, (V : Y.Opens)) ≫
          (V.2.fromSpec ≫ f) := by
      rw [affineProjectiveBundle.mapHom_π_assoc, hψ,
        IsAffineOpen.SpecMap_appLE_fromSpec f U.2 V.2 hVU]
    have step4 :
        affineProjectiveBundle.π Γ(Y, (V : Y.Opens)) Γ(F, (V : Y.Opens)) ≫
          (V.2.fromSpec ≫ f) =
        𝒰.f i ≫ F.projectiveBundleπ ≫ f := by
      rw [← Category.assoc]
      have hF : affineProjectiveBundle.π Γ(Y, (V : Y.Opens)) Γ(F, (V : Y.Opens)) ≫
            V.2.fromSpec =
          colimit.ι (projectiveBundleGluingData F).functor V ≫
            (projectiveBundleGluingData F).toBase := by
        rw [(projectiveBundleGluingData F).ι_toBase V]
        exact (Category.assoc _ _ _).symm
      rw [hF]
      exact Category.assoc _ _ _
    exact step1.trans (step2.trans (step3.trans step4))
  have hgι : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      colimit.ι (projectiveBundleGluingData F).functor V ≫ g =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
            (chartMap U V hVU) (hspan U V hVU) ≫
          colimit.ι (projectiveBundleGluingData E).functor U := by
    intro U V hVU
    let i : Good := ⟨V, ⟨U, hVU⟩⟩
    have hglue : 𝒰.f i ≫ g = chartOver i := 𝒰.ι_glueMorphisms chartOver hcompat i
    have hchosen : chartOver i =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                (f.app (chosenU i : X.Opens)).hom))
            (chartMap (chosenU i) i.1 (chosenU_spec i))
            (hspan (chosenU i) i.1 (chosenU_spec i)) ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU i) := by
      rfl
    obtain ⟨hs1, hs2, heq⟩ :=
      chartMap_agrees_on_overlaps (chosenU i : X.Opens) (U : X.Opens)
        (chosenU i).2 U.2 (V : Y.Opens) V V.2 V.2 (chosenU_spec i) hVU
    have hpull :
        pullback.fst (colimit.ι (projectiveBundleGluingData F).functor V)
            (colimit.ι (projectiveBundleGluingData F).functor V) ≫
          (affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                  (f.app (chosenU i : X.Opens)).hom))
              (chartMap (chosenU i) i.1 (chosenU_spec i))
              (hspan (chosenU i) i.1 (chosenU_spec i)) ≫
            colimit.ι (projectiveBundleGluingData E).functor (chosenU i)) =
        pullback.snd (colimit.ι (projectiveBundleGluingData F).functor V)
            (colimit.ι (projectiveBundleGluingData F).functor V) ≫
          (affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
              (chartMap U V hVU) (hspan U V hVU) ≫
            colimit.ι (projectiveBundleGluingData E).functor U) := by
      simpa only [mapHom_irrel hs1 (hspan (chosenU i) i.1 (chosenU_spec i)),
        mapHom_irrel hs2 (hspan U V hVU)] using heq
    have hindep :
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                (f.app (chosenU i : X.Opens)).hom))
            (chartMap (chosenU i) i.1 (chosenU_spec i))
            (hspan (chosenU i) i.1 (chosenU_spec i)) ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU i) =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
            (chartMap U V hVU) (hspan U V hVU) ≫
          colimit.ι (projectiveBundleGluingData E).functor U := by
      let ιV := colimit.ι (projectiveBundleGluingData F).functor V
      let a :=
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                (f.app (chosenU i : X.Opens)).hom))
            (chartMap (chosenU i) i.1 (chosenU_spec i))
            (hspan (chosenU i) i.1 (chosenU_spec i)) ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU i)
      let b :=
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
            (chartMap U V hVU) (hspan U V hVU) ≫
          colimit.ι (projectiveBundleGluingData E).functor U
      let sec : (projectiveBundleFunctor F).obj V ⟶ CategoryTheory.Limits.pullback ιV ιV :=
        CategoryTheory.Limits.pullback.lift (𝟙 _) (𝟙 _) (by simp)
      have hsec : sec ≫ CategoryTheory.Limits.pullback.fst ιV ιV = 𝟙 _ :=
        CategoryTheory.Limits.pullback.lift_fst _ _ _
      have hsec' : sec ≫ CategoryTheory.Limits.pullback.snd ιV ιV = 𝟙 _ :=
        CategoryTheory.Limits.pullback.lift_snd _ _ _
      have hleft : a = sec ≫ CategoryTheory.Limits.pullback.fst ιV ιV ≫ a :=
        ((Category.id_comp a).symm.trans (congrArg (· ≫ a) hsec).symm).trans (Category.assoc _ _ _)
      have hright : sec ≫ CategoryTheory.Limits.pullback.snd ιV ιV ≫ b = b :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hsec').trans (Category.id_comp b))
      have hmid : sec ≫ CategoryTheory.Limits.pullback.fst ιV ιV ≫ a =
          sec ≫ CategoryTheory.Limits.pullback.snd ιV ιV ≫ b :=
        congrArg (sec ≫ ·) hpull
      exact hleft.trans (hmid.trans hright)
    exact (rfl : colimit.ι (projectiveBundleGluingData F).functor V ≫ g = 𝒰.f i ≫ g)
      |>.trans hglue |>.trans hchosen |>.trans hindep
  refine ExistsUnique.intro g ⟨hgπ, fun U V hVU => ⟨hspan U V hVU, hgι U V hVU⟩⟩ ?_
  intro g' hg'
  obtain ⟨-, hg'ι⟩ := hg'
  refine 𝒰.hom_ext g' g fun i => ?_
  have hglue : 𝒰.f i ≫ g = chartOver i := 𝒰.ι_glueMorphisms chartOver hcompat i
  obtain ⟨hs', heq'⟩ := hg'ι (chosenU i) i.1 (chosenU_spec i)
  have hcast : chartOver i =
      affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
              (f.app (chosenU i : X.Opens)).hom))
          (chartMap (chosenU i) i.1 (chosenU_spec i)) hs' ≫
        colimit.ι (projectiveBundleGluingData E).functor (chosenU i) := by
    dsimp only [chartOver]
    exact congrArg
      (fun hs =>
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE (chosenU_spec i)).op).hom.comp
                (f.app (chosenU i : X.Opens)).hom))
            (chartMap (chosenU i) i.1 (chosenU_spec i)) hs ≫
          colimit.ι (projectiveBundleGluingData E).functor (chosenU i))
      (Subsingleton.elim _ hs')
  exact
    (rfl : 𝒰.f i ≫ g' = colimit.ι (projectiveBundleGluingData F).functor i.1 ≫ g').trans
      heq' |>.trans hcast.symm |>.trans hglue.symm

end AlgebraicGeometry.Scheme.Modules
