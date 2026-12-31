module
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.blowup.relative_proj.affine_chart
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u v

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousIdeal
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.affine_chart

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- The sheaf comparison identifies the transferred ordinary sheaf's affine components with
the affine-site section data, including restrictions along every affine-open inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_sections_sheaf_comparison.affine_sections_sheaf_reconstruction.affine_component_comparison"]
theorem affine_sections_affine_component_comparison
    (G : Sheaf (Scheme.AffineZariskiSite.grothendieckTopology Y) CommRingCat.{u})
    (eSite : ∀ U : Scheme.AffineZariskiSite Y,
      G.1.obj (op U) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, U.1))))
    (hSite : ∀ {U V : Scheme.AffineZariskiSite Y} (f : U ⟶ V),
      G.1.map f.op ≫ (eSite U).hom = (eSite V).hom ≫ CommRingCat.ofHom
        (A.obj.restrictGradedSectionsGradedHom (homOfLE (show (⟨U.1, U.2⟩ : Y.affineOpens) ≤ ⟨V.1, V.2⟩ from
          Scheme.AffineZariskiSite.toOpens_mono f.le))).toRingHom) :
    let F := (Scheme.AffineZariskiSite.sheafEquiv (X := Y) (A := CommRingCat)).functor.obj G
    ∃ (e : ∀ W : Y.affineOpens,
      F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1)))),
      ∀ {W W' : Y.affineOpens} (h : W ≤ W'),
        F.presheaf.map (homOfLE h).op ≫ (e W).hom =
          (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
  let E := Scheme.AffineZariskiSite.sheafEquiv (X := Y) (A := CommRingCat)
  let F := E.functor.obj G
  change ∃ (e : ∀ W : Y.affineOpens,
      F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1)))),
    ∀ {W W' : Y.affineOpens} (h : W ≤ W'),
      F.presheaf.map (homOfLE h).op ≫ (e W).hom =
        (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom
  let θ := E.unitIso.app G
  let siteOfAffine : Y.affineOpens → Scheme.AffineZariskiSite Y := fun W =>
    ⟨W.1, W.2⟩
  let affineOfSite : Scheme.AffineZariskiSite Y → Y.affineOpens := fun U =>
    ⟨U.1, U.2⟩
  let e : ∀ W : Y.affineOpens,
      F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1))) := fun W =>
    (asIso (θ.hom.hom.app (op (siteOfAffine W)))).symm ≪≫ eSite (siteOfAffine W)
  refine ⟨e, ?_⟩
  intro W W' h
  let U : Scheme.AffineZariskiSite Y := siteOfAffine W
  let V : Scheme.AffineZariskiSite Y := siteOfAffine W'
  let iOpen : W.1 ⟶ W'.1 := homOfLE h
  let I := {r : Γ(Y, W'.1) // Y.basicOpen r ≤ W.1}
  let T : I → Scheme.AffineZariskiSite Y := fun i =>
    ⟨Y.basicOpen i.1, W'.2.basicOpen i.1⟩
  let fU : ∀ i : I, T i ⟶ U := fun i => homOfLE ⟨
    Y.presheaf.map iOpen.op i.1,
    (Y.basicOpen_res i.1 iOpen.op).trans (inf_eq_right.mpr i.2)⟩
  let fV : ∀ i : I, T i ⟶ V := fun i => homOfLE ⟨i.1, rfl⟩
  let S := Sieve.ofArrows T fU
  have hS : S ∈ Scheme.AffineZariskiSite.grothendieckTopology Y U := by
    rw [Scheme.AffineZariskiSite.mem_grothendieckTopology]
    intro x hx
    obtain ⟨r, hr, hxr⟩ := W'.2.exists_basicOpen_le ⟨x, hx⟩ (h hx)
    let i : I := ⟨r, hr⟩
    exact ⟨T i, fU i, Sieve.ofArrows_mk T fU i, hxr⟩
  let θU : G.1.obj (op U) ≅ F.presheaf.obj (op W.1) := by
    change G.1.obj (op U) ≅ ((E.functor ⋙ E.inverse).obj G).obj.obj (op U)
    exact asIso (θ.hom.hom.app (op U))
  let θV : G.1.obj (op V) ≅ F.presheaf.obj (op W'.1) := by
    change G.1.obj (op V) ≅ ((E.functor ⋙ E.inverse).obj G).obj.obj (op V)
    exact asIso (θ.hom.hom.app (op V))
  let mapOpen := F.presheaf.map iOpen.op
  let ρ := θV.hom ≫ mapOpen ≫ θU.inv
  let σ := (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom ≫ (eSite U).inv
  have hρσ : ρ = σ := by
    apply G.property.hom_ext_ofArrows fU hS
    intro i
    let θT : G.1.obj (op (T i)) ≅ F.presheaf.obj (op (T i).1) := by
      change G.1.obj (op (T i)) ≅ ((E.functor ⋙ E.inverse).obj G).obj.obj (op (T i))
      exact asIso (θ.hom.hom.app (op (T i)))
    let hTU : affineOfSite (T i) ≤ W :=
      Scheme.AffineZariskiSite.toOpens_mono (fU i).le
    let hTV : affineOfSite (T i) ≤ W' :=
      Scheme.AffineZariskiSite.toOpens_mono (fV i).le
    let mapUT := F.presheaf.map (homOfLE (show (T i).1 ≤ W.1 from hTU)).op
    let mapVT := F.presheaf.map (homOfLE (show (T i).1 ≤ W'.1 from hTV)).op
    have hnatU := θ.hom.hom.naturality (fU i).op
    have hnatV := θ.hom.hom.naturality (fV i).op
    have hnatU' : G.1.map (fU i).op ≫ θT.hom = θU.hom ≫ mapUT := hnatU
    have hnatV' : G.1.map (fV i).op ≫ θT.hom = θV.hom ≫ mapVT := hnatV
    have hcancelU : θU.inv ≫ G.1.map (fU i).op = mapUT ≫ θT.inv := by
      calc
        θU.inv ≫ G.1.map (fU i).op =
            θU.inv ≫ (G.1.map (fU i).op ≫ θT.hom) ≫ θT.inv := by simp [Category.assoc]
        _ = θU.inv ≫ (θU.hom ≫ mapUT) ≫ θT.inv := by rw [hnatU']
        _ = mapUT ≫ θT.inv := by simp [Category.assoc]
    have hcancelV : θV.hom ≫ mapVT ≫ θT.inv = G.1.map (fV i).op := by
      calc
        θV.hom ≫ mapVT ≫ θT.inv = (G.1.map (fV i).op ≫ θT.hom) ≫ θT.inv := by
          change (θV.hom ≫ mapVT) ≫ θT.inv =
            (G.1.map (fV i).op ≫ θT.hom) ≫ θT.inv
          rw [← hnatV']
        _ = G.1.map (fV i).op := by simp [Category.assoc]
    have hmap : mapOpen ≫ mapUT = mapVT := by
      change F.presheaf.map iOpen.op ≫
          F.presheaf.map (homOfLE (show (T i).1 ≤ W.1 from hTU)).op =
        F.presheaf.map (homOfLE (show (T i).1 ≤ W'.1 from hTV)).op
      rw [← F.presheaf.map_comp]
      congr 1
    have hres : hTU.trans h = hTV := Subsingleton.elim _ _
    have hsiteU := hSite (f := fU i)
    have hsiteV := hSite (f := fV i)
    calc
      ρ ≫ G.1.map (fU i).op = θV.hom ≫ mapOpen ≫ mapUT ≫ θT.inv := by
        dsimp [ρ]
        calc
          (θV.hom ≫ mapOpen ≫ θU.inv) ≫ G.1.map (fU i).op =
              θV.hom ≫ mapOpen ≫ (θU.inv ≫ G.1.map (fU i).op) := by simp [Category.assoc]
          _ = θV.hom ≫ mapOpen ≫ mapUT ≫ θT.inv := by rw [hcancelU]
      _ = θV.hom ≫ mapVT ≫ θT.inv := by
        exact congrArg (fun m => θV.hom ≫ m ≫ θT.inv) hmap
      _ = G.1.map (fV i).op := hcancelV
      _ = σ ≫ G.1.map (fU i).op := by
        apply (cancel_mono (eSite (T i)).hom).mp
        calc
          G.1.map (fV i).op ≫ (eSite (T i)).hom =
              (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE hTV)).toRingHom := hsiteV
          _ = (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom ≫
              (eSite U).inv ≫ G.1.map (fU i).op ≫ (eSite (T i)).hom := by
            rw [hsiteU, Iso.inv_hom_id_assoc]
            rw [← CommRingCat.ofHom_comp]
            have hresMap : A.obj.restrictGradedSectionsGradedHom (homOfLE hTV) = (A.obj.restrictGradedSectionsGradedHom (homOfLE hTU)).comp (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) := calc
              A.obj.restrictGradedSectionsGradedHom (homOfLE hTV) =
                  A.obj.restrictGradedSectionsGradedHom (homOfLE (hTU.trans h)) := by
                rw [hres]
              _ = (A.obj.restrictGradedSectionsGradedHom (homOfLE hTU)).comp (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) :=
                  A.obj.restrictGradedSectionsGradedHom_comp (homOfLE h) (homOfLE hTU)
            exact congrArg (fun k => (eSite V).hom ≫ k)
              (congrArg CommRingCat.ofHom
                (congrArg GradedRingHom.toRingHom hresMap))
  change mapOpen ≫ θU.inv ≫ (eSite U).hom =
    θV.inv ≫ (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom
  calc
    mapOpen ≫ θU.inv ≫ (eSite U).hom = θV.inv ≫ ρ ≫ (eSite U).hom := by
      simp [ρ, Category.assoc]
    _ = θV.inv ≫ σ ≫ (eSite U).hom := by rw [hρσ]
    _ = θV.inv ≫ (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
      calc
        θV.inv ≫ σ ≫ (eSite U).hom =
            θV.inv ≫ (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom ≫
              (eSite U).inv ≫ (eSite U).hom := by simp [σ, Category.assoc]
        _ = θV.inv ≫ (eSite V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
          rw [Iso.inv_hom_id]
          simp only [Category.comp_id]

open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra in
/-- The affine section data of a quasi-coherent graded algebra is realized by an ordinary sheaf
of commutative rings, with its specified affine sections and restriction maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_sections_sheaf_comparison.affine_sections_sheaf_reconstruction"]
theorem affine_sections_sheaf_reconstruction :
    ∃ (F : TopCat.Sheaf CommRingCat.{u} Y.carrier)
      (e : ∀ W : Y.affineOpens,
        F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1)))),
      ∀ {W W' : Y.affineOpens} (h : W ≤ W'),
        F.presheaf.map (homOfLE h).op ≫ (e W).hom =
          (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
  let B := (toQuasicoherentAlgebra.obj A).obj
  let F : TopCat.Sheaf CommRingCat.{u} Y.carrier :=
    ⟨B.sectionsPresheaf, B.isSheaf_sectionsPresheaf⟩
  let e (W : Y.affineOpens) :
      CommRingCat.of (A.sections W) ≅ F.presheaf.obj (op W.1) :=
    (gradedSectionsEquiv A W.1 W.2).toRingEquiv.toCommRingCatIso
  refine ⟨F, fun W => (e W).symm, ?_⟩
  intro W W' h
  let i : W.1 ⟶ W'.1 := homOfLE h
  let f := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  let res := CommRingCat.ofHom f.toRingHom
  have he (U : Y.affineOpens) (x : A.sections U) :
      (e U).hom x = gradedSectionsHom A U.1 x := by
    let eqv := gradedSectionsEquiv A U.1 U.2
    have heq := RingEquiv.toCommRingCatIso_hom eqv.toRingEquiv
    exact (congrArg (fun g => g x) heq).trans
      ((CommRingCat.ofHom_apply _ x).trans (gradedSectionsEquiv_apply A U.1 U.2 x))
  have hmap (x : F.presheaf.obj (op W'.1)) :
      F.presheaf.map i.op x = B.restrictSections i x :=
    (congrArg (fun g => g x) (B.sectionsPresheaf_map i.op)).trans (CommRingCat.ofHom_apply _ x)
  have hres : (e W').hom ≫ F.presheaf.map i.op = res ≫ (e W).hom := by
    apply ConcreteCategory.hom_ext
    intro x
    have hfx : res x = A.obj.restrictGradedSections i x :=
      (CommRingCat.ofHom_apply _ x).trans (CommMon.restrictGradedSectionsGradedHom_apply _ _ _)
    have hleft : ((e W').hom ≫ F.presheaf.map i.op) x =
        B.restrictSections i (gradedSectionsHom A W'.1 x) :=
      (CommRingCat.comp_apply (e W').hom (F.presheaf.map i.op) x).trans
        ((hmap _).trans (congrArg (B.restrictSections i) (he W' x)))
    have hright : (res ≫ (e W).hom) x =
        gradedSectionsHom A W.1 (A.obj.restrictGradedSections i x) :=
      (CommRingCat.comp_apply res (e W).hom x).trans
        ((he W (res x)).trans (congrArg (gradedSectionsHom A W.1) hfx))
    exact hleft.trans ((restrictSections_gradedSectionsHom A W'.1 i x).trans hright.symm)
  apply (cancel_mono (e W).hom).mp
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hres, Iso.inv_hom_id_assoc]
  rfl

/-- The affine algebra maps into a reconstructed sheaf extend to a structural natural
transformation from the structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_sections_sheaf_comparison.affine_sections_structural_map"]
theorem affine_sections_structural_map
    {F : TopCat.Sheaf CommRingCat.{u} Y.carrier}
    (e : ∀ W : Y.affineOpens,
      F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1))))
    (he : ∀ {W W' : Y.affineOpens} (h : W ≤ W'),
      F.presheaf.map (homOfLE h).op ≫ (e W).hom =
        (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) :
    ∃ α : Y.presheaf ⟶ F.presheaf,
      ∀ W : Y.affineOpens,
        α.app (op W.1) ≫ (e W).hom =
          CommRingCat.ofHom (algebraMap Γ(Y, W.1) ((⨁ n, Γ(A.obj.X n, W.1)))) := by
  let G := Scheme.AffineZariskiSite.toOpensFunctor Y
  let η : G.op ⋙ Y.presheaf ⟶ G.op ⋙ F.presheaf := {
    app := fun W =>
      let U : Y.affineOpens :=
        ⟨G.obj W.unop, W.unop.2⟩
      let this : CommRing ((⨁ n, Γ(A.obj.X n, U.1))) := A.commRing U
      let this : Algebra Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1))) := (inferInstanceAs (Algebra Γ(Y, U.1) (⨁ n, Γ(A.obj.X n, U.1))))
      CommRingCat.ofHom (algebraMap Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1)))) ≫ (e U).inv
    naturality := by
      intro W W' f
      let U : Y.affineOpens :=
        ⟨G.obj W'.unop, W'.unop.2⟩
      let V : Y.affineOpens :=
        ⟨G.obj W.unop, W.unop.2⟩
      let this : CommRing ((⨁ n, Γ(A.obj.X n, U.1))) := A.commRing U
      let this : Algebra Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1))) := (inferInstanceAs (Algebra Γ(Y, U.1) (⨁ n, Γ(A.obj.X n, U.1))))
      let this : CommRing ((⨁ n, Γ(A.obj.X n, V.1))) := A.commRing V
      let this : Algebra Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1))) := (inferInstanceAs (Algebra Γ(Y, V.1) (⨁ n, Γ(A.obj.X n, V.1))))
      have h' : W'.unop ≤ W.unop := leOfHom f.unop
      have h : U ≤ V := by
        change U.1 ≤ V.1
        exact Scheme.AffineZariskiSite.toOpens_mono h'
      have hmap : G.map f.unop = homOfLE h := by
        apply Subsingleton.elim
      have hAlg :
          Y.presheaf.map (G.map f.unop).op ≫
              CommRingCat.ofHom (algebraMap Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1)))) =
            CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫
              CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
        rw [hmap]
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact (A.res_algebraMap h r).symm
      have he' := he h
      rw [← hmap] at he'
      change Y.presheaf.map (G.map f.unop).op ≫
          (CommRingCat.ofHom (algebraMap Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1)))) ≫ (e U).inv) =
        (CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫ (e V).inv) ≫
          F.presheaf.map (G.map f.unop).op
      apply (cancel_mono (e U).hom).mp
      calc
        (Y.presheaf.map (G.map f.unop).op ≫
            (CommRingCat.ofHom (algebraMap Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1)))) ≫ (e U).inv)) ≫ (e U).hom =
            Y.presheaf.map (G.map f.unop).op ≫
              CommRingCat.ofHom (algebraMap Γ(Y, U.1) ((⨁ n, Γ(A.obj.X n, U.1)))) := by
                simp [Category.assoc]
        _ = CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫
              CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := hAlg
        _ = ((CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫ (e V).inv) ≫
              F.presheaf.map (G.map f.unop).op) ≫ (e U).hom := by
                calc
                  _ = CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫
                      (e V).inv ≫ (e V).hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom := by
                        simp
                  _ = CommRingCat.ofHom (algebraMap Γ(Y, V.1) ((⨁ n, Γ(A.obj.X n, V.1)))) ≫
                      (e V).inv ≫ (F.presheaf.map (G.map f.unop).op ≫ (e U).hom) := by
                        rw [← he']
                        rfl
                  _ = _ := by rfl
  }
  let R := Functor.IsCoverDense.restrictHomEquivHom
    (G := G) (ℱ := Y.presheaf) (ℱ' := F)
  let α := R η
  have hα : Functor.whiskerLeft G.op α = η := by
    change R.symm α = η
    exact R.symm_apply_apply η
  refine ⟨α, ?_⟩
  intro W
  let U : Y.AffineZariskiSite := ⟨W.1, W.2⟩
  let U' : Y.affineOpens := ⟨G.obj U, U.2⟩
  have hU' : U' = W := by
    apply Subtype.ext
    rfl
  rw [← hU']
  let this : Algebra Γ(Y, U'.1) ((⨁ n, Γ(A.obj.X n, U'.1))) := (inferInstanceAs (Algebra Γ(Y, U'.1) (⨁ n, Γ(A.obj.X n, U'.1))))
  have hW : α.app (op U'.1) =
      CommRingCat.ofHom (algebraMap Γ(Y, U'.1) ((⨁ n, Γ(A.obj.X n, U'.1)))) ≫ (e U').inv := by
    let this : Algebra Γ(Y, U'.1) ((⨁ n, Γ(A.obj.X n, U'.1))) := (inferInstanceAs (Algebra Γ(Y, U'.1) (⨁ n, Γ(A.obj.X n, U'.1))))
    exact congrArg (fun f => f.app (op U)) hα
  rw [hW]
  simp

/-- Reconstruction on the affine basis as an ordinary sheaf of commutative rings with its
structure morphism. The section isomorphisms carry the specified internal gradings and graded
restrictions; the restricted structural natural transformation is coequifibered. This comparison
is explicitly unfinished and is not an extra hypothesis on A. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_sections_sheaf_comparison"]
theorem affine_sections_sheaf :
    ∃ (F : TopCat.Sheaf CommRingCat.{u} Y.carrier)
      (α : Y.presheaf ⟶ F.presheaf)
      (e : ∀ W : Y.affineOpens,
        F.presheaf.obj (op W.1) ≅ CommRingCat.of ((⨁ n, Γ(A.obj.X n, W.1)))),
      (∀ W : Y.affineOpens,
        α.app (op W.1) ≫ (e W).hom =
          CommRingCat.ofHom (algebraMap Γ(Y, W.1) ((⨁ n, Γ(A.obj.X n, W.1))))) ∧
      (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
        F.presheaf.map (homOfLE h).op ≫ (e W).hom =
          (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) ∧
      (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor Y).op α).Coequifibered := by
  obtain ⟨F, e, he⟩ := affine_sections_sheaf_reconstruction A
  obtain ⟨α, hα⟩ := affine_sections_structural_map A e he
  refine ⟨F, α, e, hα, he, ?_⟩
  intro U V f
  let W' : Y.affineOpens := ⟨U.unop.1, U.unop.2⟩
  let W : Y.affineOpens := ⟨V.unop.1, V.unop.2⟩
  let h : W ≤ W' := by
    change W.1 ≤ W'.1
    exact Scheme.AffineZariskiSite.toOpens_mono (leOfHom f.unop)
  change IsPushout (Y.presheaf.map (homOfLE h).op)
    (α.app (op W'.1)) (α.app (op W.1)) (F.presheaf.map (homOfLE h).op)
  refine (A.isPushout h).of_iso (Iso.refl _) (Iso.refl _) (e W').symm (e W).symm ?_ ?_ ?_ ?_
  · rfl
  · rw [← hα W']
    simp [Category.assoc]
  · rw [← hα W]
    simp [Category.assoc]
  · symm
    calc
      (e W').inv ≫ F.presheaf.map (homOfLE h).op =
          (e W').inv ≫ (F.presheaf.map (homOfLE h).op ≫ (e W).hom) ≫ (e W).inv := by
            simp [Category.assoc]
      _ = (e W').inv ≫ ((e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) ≫
          (e W).inv := by rw [he h]
      _ = CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom ≫ (e W).inv := by simp [Category.assoc]

/-- Compatibility bridge: the existing affine pushout of section rings also exhibits graded
restriction as scalar extension. -/
private theorem gradedSections_isBaseChange {W W' : Y.affineOpens} (h : W ≤ W') :
    let R := Γ(Y, W'.1)
    let S := Γ(Y, W.1)
    let B := A.sections W
    letI : Algebra R S := (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op).hom.toAlgebra
    letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
    letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    IsBaseChange S ({ (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom with
      commutes' := fun r => A.res_algebraMap h r } : A.sections W' →ₐ[R] B).toLinearMap := by
  intro R S B
  let : Algebra R S := (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op).hom.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  let : Algebra (A.sections W') B :=
    (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom.toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R (A.sections W') B := IsScalarTower.of_algebraMap_eq fun r =>
    (A.res_algebraMap h r).symm
  have hpush : Algebra.IsPushout R S (A.sections W') B :=
    CommRingCat.isPushout_iff_isPushout.mp
      (QuasiCoherentGradedAlgebra.isPushout A h)
  exact hpush.out

/-- For affine opens W ≤ W', the irrelevant ideal of Γ(W, A) is generated by the image of the
irrelevant ideal of Γ(W', A); this is the hypothesis needed to define Proj.map for res. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.irrelevant_ideal_restriction"]
theorem irrelevant_le_map {W W' : Y.affineOpens} (h : W ≤ W') :
    (A.obj.gradedSectionsGrading W.1)₊ ≤ (A.obj.gradedSectionsGrading W'.1)₊.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) := by
  let R := Γ(Y, W'.1)
  let S := Γ(Y, W.1)
  let B := A.sections W
  let : Algebra R S := (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op).hom.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (A.obj.gradedSectionsGrading W'.1)
    (A.obj.restrictGradedSectionsGradedHom (homOfLE h))
    (A.res_algebraMap h) (gradedSections_isBaseChange A h)

/-- Affine base change for the restriction of a quasi-coherent graded algebra to affine opens
W ≤ W': the square formed by Proj (Γ(W, A)), Proj (Γ(W', A)), W and W' is a pullback of schemes,
so Proj (Γ(W, A)) is the preimage of W in Proj (Γ(W', A)). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_restriction_pullback"]
theorem affine_restriction_isPullback {W W' : Y.affineOpens} (h : W ≤ W') :
    IsPullback (Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h) :
        A.obj.gradedSectionsGrading W'.1 →+*ᵍ A.obj.gradedSectionsGrading W.1) (irrelevant_le_map A h))
      ((affineProjConstruction (A.obj.gradedSectionsGrading W.1)).1 ≫ W.2.isoSpec.inv)
      ((affineProjConstruction (A.obj.gradedSectionsGrading W'.1)).1 ≫ W'.2.isoSpec.inv) (Y.homOfLE h) := by
  let R := Γ(Y, W'.1)
  let S := Γ(Y, W.1)
  let B := A.sections W
  let : Algebra R S := (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op).hom.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let 𝒜₀ := A.obj.gradedSectionsGrading W'.1
  let 𝒜₁ := A.obj.gradedSectionsGrading W.1
  let f : 𝒜₀ →+*ᵍ 𝒜₁ := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  have hpb : IsPullback (Proj.map f (irrelevant_le_map A h))
      (Proj.toSpecCoeff 𝒜₁) (Proj.toSpecCoeff 𝒜₀)
      (Spec.map (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op)) :=
    Proj.isPullback_map_of_isBaseChange 𝒜₀ f (A.res_algebraMap h) (gradedSections_isBaseChange A h)
  refine hpb.of_iso (Iso.refl _) (Iso.refl _) W.2.isoSpec.symm W'.2.isoSpec.symm ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · change Spec.map (Y.presheaf.map (homOfLE (show W.1 ≤ W'.1 from h)).op) ≫ W'.2.isoSpec.inv =
      W.2.isoSpec.inv ≫ Y.homOfLE h
    rw [← cancel_mono W'.1.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]
    exact W'.2.map_fromSpec W.2 (homOfLE h).op

/-- The pushout description of the graded section rings gives the graded scalar-extension
identification and identifies its Proj comparison with the restriction square, compatibly with
the affine chart structure maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.affine_restriction_pullback.graded_base_change_comparison"]
theorem affine_restriction_graded_base_change_comparison
    {W W' : Y.affineOpens} (h : W ≤ W') :
    let R := Γ(Y, W'.1)
    let S := Γ(Y, W.1)
    letI : Algebra R S := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra;
    let 𝒜S := fun n => Submodule.baseChange S (A.obj.gradedSectionsGrading W'.1 n)
    let πR := (affineProjConstruction (A.obj.gradedSectionsGrading W'.1)).1
    let sR := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let πS := (affineProjConstruction 𝒜S).1
    let κ : A.obj.gradedSectionsGrading W'.1 →+*ᵍ 𝒜S :=
      { toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := (⨁ n, Γ(A.obj.X n, W'.1)))).toRingHom
        map_mem := by
          intro n x hx
          exact Submodule.tmul_mem_baseChange_of_mem 1 hx }
    let β : Proj 𝒜S ≅ pullback πR sR := Proj.baseChangeIso (A.obj.gradedSectionsGrading W'.1) S
    ∃ hk : 𝒜S₊ ≤ (A.obj.gradedSectionsGrading W'.1)₊.map κ,
      β.hom ≫ pullback.fst πR sR = Proj.map κ hk ∧
      β.hom ≫ pullback.snd πR sR = πS ∧
    ∃ φ : 𝒜S →+*ᵍ A.obj.gradedSectionsGrading W.1,
      Function.Bijective φ ∧
      (∀ s : S, φ (s ⊗ₜ[R] (1 : (⨁ n, Γ(A.obj.X n, W'.1)))) =
        algebraMap S ((⨁ n, Γ(A.obj.X n, W.1))) s) ∧
      (∀ x : (⨁ n, Γ(A.obj.X n, W'.1)), φ (1 ⊗ₜ[R] x) = A.obj.restrictGradedSectionsGradedHom (homOfLE h) x) ∧
      ∃ e : Proj (A.obj.gradedSectionsGrading W.1) ≅
          pullback
            ((affineProjConstruction (A.obj.gradedSectionsGrading W'.1)).1 ≫ W'.2.isoSpec.inv)
            (Y.homOfLE h),
        e.hom ≫ pullback.fst
            ((affineProjConstruction (A.obj.gradedSectionsGrading W'.1)).1 ≫ W'.2.isoSpec.inv) (Y.homOfLE h) =
          Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h) :
              A.obj.gradedSectionsGrading W'.1 →+*ᵍ A.obj.gradedSectionsGrading W.1) (irrelevant_le_map A h) ∧
        e.hom ≫ pullback.snd
            ((affineProjConstruction (A.obj.gradedSectionsGrading W'.1)).1 ≫ W'.2.isoSpec.inv)
            (Y.homOfLE h) =
          (affineProjConstruction (A.obj.gradedSectionsGrading W.1)).1 ≫ W.2.isoSpec.inv := by
  intro R S 𝒜S πR sR πS κ β
  let : Algebra R S := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
  let : Algebra R (A.sections W) :=
    ((algebraMap S (A.sections W)).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S (A.sections W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let 𝒜₀ := A.obj.gradedSectionsGrading W'.1
  let 𝒜₁ := A.obj.gradedSectionsGrading W.1
  let f : 𝒜₀ →+*ᵍ 𝒜₁ := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  have hf : ∀ r : R, f (algebraMap R (A.sections W') r) = algebraMap R (A.sections W) r :=
    A.res_algebraMap h
  have hbc := gradedSections_isBaseChange A h
  let φ : 𝒜S →+*ᵍ 𝒜₁ := TauCeti.GradedAlgebra.baseChangeLift 𝒜₀ f hf
  have hk : 𝒜S₊ ≤ 𝒜₀₊.map κ :=
    HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜₀
  have hφbij : Function.Bijective φ :=
    TauCeti.GradedAlgebra.bijective_baseChangeLift hbc
  have hβfst : β.hom ≫ pullback.fst πR sR = Proj.map κ hk :=
    (Proj.baseChangeIso_hom_fst 𝒜₀ S).trans (Proj.baseChangeProjection_def 𝒜₀ S)
  have hβsnd : β.hom ≫ pullback.snd πR sR = πS :=
    Proj.baseChangeIso_hom_snd 𝒜₀ S
  refine ⟨hk, hβfst, hβsnd, φ, hφbij, ?_, ?_, ?_⟩
  · intro s
    rw [TauCeti.GradedAlgebra.baseChangeLift_tmul, map_one, Algebra.smul_def, mul_one]
  · intro x
    rw [TauCeti.GradedAlgebra.baseChangeLift_tmul, one_smul]
  · let hpb := affine_restriction_isPullback A h
    exact ⟨hpb.isoPullback, hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd⟩

/-- The relative gluing datum of the relative projective spectrum Proj_Y(A) of a quasi-coherent
graded O_Y-algebra A, over the cover of Y by all affine opens ordered by inclusion. Its charts
and their structure morphisms are those of the library's datum
`CategoryTheory.CommMon.relativeProjGluingData`: the chart over W is Proj (⨁ n, Γ(W, A_n)) with
the coefficient projection to Spec Γ(Y, W) ≅ W. The transition map for any inclusion W ≤ W'
(not only basic opens, which is all the library's index has) is `Proj.map` of the library's
graded restriction of sections, and every restriction square is a pullback.
The grading is `CategoryTheory.CommMon.gradedSectionsGrading` on the direct sum of homogeneous
sections identified with the affine sections of the algebra by
`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.relative_gluing_datum"]
noncomputable def relativeGluingData : Y.directedAffineCover.RelativeGluingData where
  functor :=
    ({ obj := fun (W : Y.affineOpens) => Proj (A.obj.gradedSectionsGrading W.1)
       map := fun {W W' : Y.affineOpens} h =>
         Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE (leOfHom h : W ≤ W')))
           (irrelevant_le_map A (leOfHom h))
       map_id := fun (W : Y.affineOpens) =>
         (AlgebraicGeometry.Proj.map_congr (A.obj.restrictGradedSectionsGradedHom_id W.1) _ _).trans
           Proj.map_id
       map_comp := fun {_ _ _ : Y.affineOpens} h h' =>
          (AlgebraicGeometry.Proj.map_congr
            (A.obj.restrictGradedSectionsGradedHom_comp
              (homOfLE (leOfHom h')) (homOfLE (leOfHom h))) _
           (irrelevant_le_map_comp (irrelevant_le_map A (leOfHom h'))
             (irrelevant_le_map A (leOfHom h)))).trans
           (Proj.map_comp _ _ _ _) } :
      Y.affineOpens ⥤ Scheme.{u})
  natTrans :=
    { app := fun (W : Y.affineOpens) => A.obj.relativeProjGluingData.natTrans.app ⟨W.1, W.2⟩
      naturality := fun {_ _ : Y.affineOpens} h =>
        (affine_restriction_isPullback A (leOfHom h)).w }
  equifibered := fun {_ _} h => affine_restriction_isPullback A (leOfHom h)

/-- A morphism whose source and target charts are identified with the same pullbacks over an
open cover gives a pullback square over the identity of the base. -/
private theorem isPullback_of_chart_pullbacks
    (𝒰 : Y.OpenCover.{v}) {Z X : Scheme.{u}} {q : Z ⟶ Y} {p : X ⟶ Y}
    {f : Z ⟶ X} {C : 𝒰.I₀ → Scheme.{u}}
    {π : ∀ i, C i ⟶ 𝒰.X i} {ι : ∀ i, C i ⟶ Z} {j : ∀ i, C i ⟶ X}
    (hq : ∀ i, IsPullback (ι i) (π i) q (𝒰.f i))
    (hp : ∀ i, IsPullback (j i) (π i) p (𝒰.f i))
    (fac : ∀ i, ι i ≫ f = j i) :
    IsPullback q f (𝟙 Y) p := by
  apply Scheme.isPullback_of_openCover q f (𝟙 Y) p 𝒰
  intro i
  change IsPullback (pullback.snd q (𝒰.f i)) (pullback.fst q (𝒰.f i) ≫ f)
    (𝒰.f i ≫ 𝟙 Y) p
  rw [Category.comp_id]
  apply (hp i).flip.of_iso (hq i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa only [Iso.refl_hom, Category.comp_id] using (hq i).isoPullback_hom_snd.symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc,
      (hq i).isoPullback_hom_fst, fac i]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

section

variable (d : Y.directedAffineCover.RelativeGluingData)

/-- Compatible chart maps that exhibit each chart as a pullback over its affine open
determine a unique comparison isomorphism over the base. -/
private theorem relativeGluingData_unique_all_affines {X : Scheme.{u}} (p : X ⟶ Y)
    (j : ∀ W : Y.affineOpens, d.functor.obj W ⟶ X)
    (hcomp : ∀ {W W' : Y.affineOpens} (h : W ≤ W'), d.functor.map (homOfLE h) ≫ j W' = j W)
    (hpull : ∀ W : Y.affineOpens,
      IsPullback (j W) (d.natTrans.app W : d.functor.obj W ⟶ (W.1 : Scheme.{u})) p W.1.ι) :
    ∃! φ : d.glued ≅ X, φ.hom ≫ p = d.toBase ∧ ∀ W : Y.affineOpens, colimit.ι d.functor W ≫ φ.hom = j W := by
  let c : Cocone d.functor :=
    { pt := X
      ι := { app := j
             naturality := by
               intro W W' h
               exact hcomp (leOfHom h) } }
  let f : d.glued ⟶ X := colimit.desc d.functor c
  have hfac (W : Y.affineOpens) : colimit.ι d.functor W ≫ f = j W := colimit.ι_desc c W
  have hpb : IsPullback d.toBase f (𝟙 Y) p :=
    isPullback_of_chart_pullbacks Y.directedAffineCover
      (fun W => (d.isPullback_natTrans_ι_toBase W).flip) hpull hfac
  let : IsIso f := hpb.isIso_snd_of_isIso
  refine ⟨asIso f, ⟨hpb.w.symm.trans (Category.comp_id _), hfac⟩, ?_⟩
  intro φ hφ
  apply Iso.ext
  apply colimit.hom_ext
  intro W
  exact (hφ.2 W).trans (hfac W).symm

/-- Compatible maps on a chosen affine cover descend to the glued scheme and extend to
all affine charts. -/
private theorem relativeGluingData_unique_chosen_affines
    (I : Type v) (U : I → Y.affineOpens) (hUcov : ∀ y : Y, ∃ i, y ∈ (U i).1) :
    (∀ i, IsOpenImmersion (colimit.ι d.functor (U i))) ∧
    (∀ x : d.glued, ∃ i, x ∈ Set.range (colimit.ι d.functor (U i))) ∧
    (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
      d.functor.map (homOfLE hi) ≫ colimit.ι d.functor (U i) = d.functor.map (homOfLE hj) ≫ colimit.ι d.functor (U j)) ∧
    (∀ {X : Scheme.{u}} (p : X ⟶ Y) (k : ∀ i : I, d.functor.obj (U i) ⟶ X),
      (∀ i, IsPullback (k i) (d.natTrans.app (U i)) p (U i).1.ι) →
      (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
        d.functor.map (homOfLE hi) ≫ k i = d.functor.map (homOfLE hj) ≫ k j) →
      (∃! φ : d.glued ≅ X, φ.hom ≫ p = d.toBase ∧ ∀ i, colimit.ι d.functor (U i) ≫ φ.hom = k i) ∧
      ∃ j : ∀ W : Y.affineOpens, d.functor.obj W ⟶ X,
        (∀ i, j (U i) = k i) ∧
        (∀ {W W' : Y.affineOpens} (h : W ≤ W'), d.functor.map (homOfLE h) ≫ j W' = j W) ∧
        (∀ W : Y.affineOpens, IsPullback (j W) (d.natTrans.app W) p W.1.ι) ∧
        ∃! φ : d.glued ≅ X, φ.hom ≫ p = d.toBase ∧ ∀ W : Y.affineOpens, colimit.ι d.functor W ≫ φ.hom = j W) := by
  have hopen (i : I) : IsOpenImmersion (colimit.ι d.functor (U i)) := d.cover.map_prop (U i)
  have hcov (x : d.glued) : ∃ i, x ∈ Set.range (colimit.ι d.functor (U i)) := by
    obtain ⟨i, hi⟩ := hUcov (d.toBase x)
    refine ⟨i, ?_⟩
    rw [← d.preimage_toBase_eq_range_ι (U i)]
    exact ⟨⟨d.toBase x, hi⟩, rfl⟩
  refine ⟨hopen, hcov, fun i j _ hi hj =>
    (colimit.w d.functor (homOfLE hi)).trans (colimit.w d.functor (homOfLE hj)).symm, ?_⟩
  intro X p k hk hkoverlap
  let 𝒱 : d.glued.OpenCover.{v} :=
    { I₀ := I, X := fun i => d.functor.obj (U i), f := fun i => colimit.ι d.functor (U i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hcov, hopen⟩ }
  have overlap (i j : I) :
      pullback.fst (𝒱.f i) (𝒱.f j) ≫ k i = pullback.snd (𝒱.f i) (𝒱.f j) ≫ k j := by
    let 𝒲 := d.cover.intersectionOfLocallyDirected (U i) (U j)
    apply 𝒲.hom_ext
    rintro ⟨W, hi, hj⟩
    change Y.affineOpens at W
    let wi : W ⟶ U i := hi
    let wj : W ⟶ U j := hj
    let gi := d.functor.map wi
    let gj := d.functor.map wj
    have h : gi ≫ colimit.ι d.functor (U i) = gj ≫ colimit.ι d.functor (U j) :=
      (colimit.w d.functor wi).trans (colimit.w d.functor wj).symm
    change pullback.lift gi gj h ≫ pullback.fst _ _ ≫ k i =
      pullback.lift gi gj h ≫ pullback.snd _ _ ≫ k j
    exact (pullback.lift_fst_assoc _ _ _ _).trans
      ((hkoverlap i j (leOfHom wi) (leOfHom wj)).trans
        (pullback.lift_snd_assoc _ _ _ _).symm)
  let f : d.glued ⟶ X := 𝒱.glueMorphisms k overlap
  have hfac (i : I) : colimit.ι d.functor (U i) ≫ f = k i := 𝒱.ι_glueMorphisms k overlap i
  let 𝒰 : Y.OpenCover.{v} :=
    { I₀ := I, X := fun i => (U i).1, f := fun i => (U i).1.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun y => (hUcov y).imp (fun i hi => ⟨⟨y, hi⟩, rfl⟩),
          fun i => inferInstanceAs (IsOpenImmersion (U i).1.ι)⟩ }
  have hpb : IsPullback d.toBase f (𝟙 Y) p :=
    isPullback_of_chart_pullbacks 𝒰
      (fun i => (d.isPullback_natTrans_ι_toBase (U i)).flip) hk hfac
  let : IsIso f := hpb.isIso_snd_of_isIso
  have hf : f ≫ p = d.toBase := hpb.w.symm.trans (Category.comp_id _)
  let j : ∀ W : Y.affineOpens, d.functor.obj W ⟶ X := fun W => colimit.ι d.functor W ≫ f
  have hjcomp {W W' : Y.affineOpens} (h : W ≤ W') : d.functor.map (homOfLE h) ≫ j W' = j W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (colimit.w d.functor (homOfLE h)))
  have hjpull (W : Y.affineOpens) : IsPullback (j W) (d.natTrans.app W) p W.1.ι := by
    have hw : IsPullback (j W) (d.natTrans.app W) p (W.1.ι ≫ 𝟙 Y) :=
      (d.isPullback_natTrans_ι_toBase W).flip.paste_horiz hpb.flip
    exact (Category.comp_id W.1.ι) ▸ hw
  refine ⟨⟨asIso f, ⟨hf, hfac⟩, ?_⟩, j, hfac, (fun h => hjcomp h), hjpull,
    relativeGluingData_unique_all_affines d p j (fun h => hjcomp h) hjpull⟩
  intro φ hφ
  apply Iso.ext
  apply 𝒱.hom_ext
  intro i
  exact (hφ.2 i).trans (hfac i).symm

end

/-- Characterization on all affine opens, and the chosen-cover presentation and comparison.
The chosen-cover clause includes extension of compatible chosen-chart maps to every affine open. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.cover_independence"]
theorem relativeGluingData_unique :
    let π := fun W : Y.affineOpens =>
      (affineProjConstruction (A.obj.gradedSectionsGrading W.1)).1 ≫ W.2.isoSpec.inv
    let Z := (relativeGluingData A).glued
    let pZ := (relativeGluingData A).toBase
    let ι := fun W : Y.affineOpens => colimit.ι (relativeGluingData A).functor W
    (∀ {X : Scheme.{u}} (p : X ⟶ Y)
      (j : ∀ W : Y.affineOpens, Proj (A.obj.gradedSectionsGrading W.1) ⟶ X),
      (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
        Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) (irrelevant_le_map A h) ≫ j W' = j W) →
      (∀ W : Y.affineOpens, IsPullback (j W) (π W) p W.1.ι) →
      ∃! φ : Z ≅ X, φ.hom ≫ p = pZ ∧
        ∀ W : Y.affineOpens, ι W ≫ φ.hom = j W) ∧
    (∀ (I : Type v) (U : I → Y.affineOpens),
      (∀ y : Y, ∃ i, y ∈ (U i).1) →
      (∀ i, IsOpenImmersion (ι (U i))) ∧
      (∀ x : Z, ∃ i, x ∈ Set.range (ι (U i))) ∧
      (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
        Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hi)) (irrelevant_le_map A hi) ≫ ι (U i) =
          Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hj)) (irrelevant_le_map A hj) ≫ ι (U j)) ∧
      (∀ {X : Scheme.{u}} (p : X ⟶ Y)
        (k : ∀ i : I, Proj (A.obj.gradedSectionsGrading (U i).1) ⟶ X),
        (∀ i, IsPullback (k i) (π (U i)) p (U i).1.ι) →
        (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
          Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hi)) (irrelevant_le_map A hi) ≫ k i =
            Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hj)) (irrelevant_le_map A hj) ≫ k j) →
        (∃! φ : Z ≅ X, φ.hom ≫ p = pZ ∧
          ∀ i, ι (U i) ≫ φ.hom = k i) ∧
        ∃ j : ∀ W : Y.affineOpens, Proj (A.obj.gradedSectionsGrading W.1) ⟶ X,
          (∀ i, j (U i) = k i) ∧
          (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
            Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) (irrelevant_le_map A h) ≫ j W' = j W) ∧
          (∀ W : Y.affineOpens, IsPullback (j W) (π W) p W.1.ι) ∧
          ∃! φ : Z ≅ X, φ.hom ≫ p = pZ ∧
            ∀ W : Y.affineOpens, ι W ≫ φ.hom = j W)) := by
  exact ⟨fun p j hcomp hpull =>
    relativeGluingData_unique_all_affines (relativeGluingData A) p j
      (fun h => hcomp h) hpull,
    fun I U hUcov => relativeGluingData_unique_chosen_affines (relativeGluingData A) I U hUcov⟩

/-- The relative Proj colimit with chart restrictions, sheaf reconstruction, all-affine
uniqueness, and chosen-cover independence. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing"]
noncomputable def relativeProj :
    let ordinaryAlgebra : Prop :=
      ∃ (F : TopCat.Sheaf CommRingCat.{u} Y.carrier)
        (α : Y.presheaf ⟶ F.presheaf)
        (e : ∀ W : Y.affineOpens,
          F.presheaf.obj (op W.1) ≅ CommRingCat.of (A.sections W)),
        (∀ W : Y.affineOpens,
          α.app (op W.1) ≫ (e W).hom =
            CommRingCat.ofHom (algebraMap Γ(Y, W.1) (A.sections W))) ∧
        (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
          F.presheaf.map (homOfLE h).op ≫ (e W).hom =
            (e W').hom ≫ CommRingCat.ofHom (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) ∧
        (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor Y).op α).Coequifibered
    let π := fun W : Y.affineOpens =>
      (affineProjConstruction (A.grading W)).1 ≫ W.2.isoSpec.inv
    (X : Over Y) × { ι : ∀ W : Y.affineOpens, Proj (A.grading W) ⟶ X.left //
      ordinaryAlgebra ∧
      (∀ W : Y.affineOpens, IsPullback (π W) (ι W) W.1.ι X.hom) ∧
      (∀ {X' : Scheme.{u}} (p : X' ⟶ Y)
        (j : ∀ W : Y.affineOpens, Proj (A.grading W) ⟶ X'),
        (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
          Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) (irrelevant_le_map A h) ≫ j W' = j W) →
        (∀ W : Y.affineOpens, IsPullback (j W) (π W) p W.1.ι) →
        ∃! φ : X.left ≅ X', φ.hom ≫ p = X.hom ∧
          ∀ W : Y.affineOpens, ι W ≫ φ.hom = j W) ∧
      (∀ (I : Type v) (U : I → Y.affineOpens),
        (∀ y : Y, ∃ i, y ∈ (U i).1) →
        (∀ i, IsOpenImmersion (ι (U i))) ∧
        (∀ x : X.left, ∃ i, x ∈ Set.range (ι (U i))) ∧
        (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
          Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hi)) (irrelevant_le_map A hi) ≫ ι (U i) =
            Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hj)) (irrelevant_le_map A hj) ≫ ι (U j)) ∧
        (∀ {X' : Scheme.{u}} (p : X' ⟶ Y)
          (k : ∀ i : I, Proj (A.grading (U i)) ⟶ X'),
          (∀ i, IsPullback (k i) (π (U i)) p (U i).1.ι) →
          (∀ (i j : I) {W : Y.affineOpens} (hi : W ≤ U i) (hj : W ≤ U j),
            Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hi)) (irrelevant_le_map A hi) ≫ k i =
              Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hj)) (irrelevant_le_map A hj) ≫ k j) →
          (∃! φ : X.left ≅ X', φ.hom ≫ p = X.hom ∧
            ∀ i, ι (U i) ≫ φ.hom = k i) ∧
          ∃ j : ∀ W : Y.affineOpens, Proj (A.grading W) ⟶ X',
            (∀ i, j (U i) = k i) ∧
            (∀ {W W' : Y.affineOpens} (h : W ≤ W'),
              Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) (irrelevant_le_map A h) ≫ j W' = j W) ∧
            (∀ W : Y.affineOpens, IsPullback (j W) (π W) p W.1.ι) ∧
            ∃! φ : X.left ≅ X', φ.hom ≫ p = X.hom ∧
              ∀ W : Y.affineOpens, ι W ≫ φ.hom = j W)) } := by
  refine ⟨Over.mk (relativeGluingData A).toBase,
    ⟨fun W => colimit.ι (relativeGluingData A).functor W, ?_⟩⟩
  exact ⟨affine_sections_sheaf A,
    fun W => (relativeGluingData A).isPullback_natTrans_ι_toBase W,
    (relativeGluingData_unique.{u, v} A).1, (relativeGluingData_unique.{u, v} A).2⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
