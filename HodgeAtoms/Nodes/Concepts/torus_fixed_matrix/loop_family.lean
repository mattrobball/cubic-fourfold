module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_matrices
public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.group_like
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.comul

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- The matrix of a multiplicative natural family of loops at the generic point of the torus is
group-like. -/
theorem loopFamily_isTorusMatrix {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} {A₀ I B : Type u} [CommRing A₀]
    [CommRing B] (Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck)
    (label : ∀ D : Over (Spec (CommRingCat.of A₀)), (D ⟶ (torusSpec A₀ I).X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
    (hvert : ∀ D a, (label D a).base = 𝟙 _) {n : ℕ} (ρ : LoopMatrices A Z n) (f : A₀ →+* B)
    (m : ∀ (D : Over (Spec (CommRingCat.of A₀))), ∀ v : D.left ⟶ Spec (CommRingCat.of B),
      v ≫ Spec.map (CommRingCat.ofHom f) = D.hom → ∀ a : D ⟶ (torusSpec A₀ I).X,
        {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a})
    (hone : (m (Over.mk (Spec.map (CommRingCat.ofHom f))) (𝟙 _) (Category.id_comp _) 1).val = 𝟙 _)
    (hmul : ∀ (D : Over (Spec (CommRingCat.of A₀))) (v : D.left ⟶ Spec (CommRingCat.of B))
      (hv : v ≫ Spec.map (CommRingCat.ofHom f) = D.hom), ∀ a c,
        (m D v hv (a * c)).val = (m D v hv a).val ≫ (m D v hv c).val)
    (hnat : ∀ {D E : Over (Spec (CommRingCat.of A₀))} (e : E ⟶ D)
      (v : D.left ⟶ Spec (CommRingCat.of B)) (hv : v ≫ Spec.map (CommRingCat.ofHom f) = D.hom),
        ∀ a, (m D v hv a).val ≫ Z.map e.op =
          Z.map e.op ≫ (m E (e.left ≫ v) (by rw [Category.assoc, hv, Over.w]) (e ≫ a)).val)
    (hv) (h) :
    IsTorusMatrix (ρ.mat (MonoidAlgebra B (Multiplicative (I →₀ ℤ)))
      ((algebraMap B (MonoidAlgebra B (Multiplicative (I →₀ ℤ)))).comp f)
      (m (Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap B _).comp f))))
        (Spec.map (CommRingCat.ofHom (algebraMap B _))) hv
        (torusPoint _ (MonoidAlgebra.mapRingHom (Multiplicative (I →₀ ℤ)) f) h)).val) := by
  let G := Multiplicative (I →₀ ℤ)
  have vert {D a} (m : {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}) :
      m.val.base.base = 𝟙 _ := by rw [m.property]; exact hvert D a
  have str (R : Type u) [CommRing R] (q : B →+* R) (f' : A₀ →+* R) (hq : q.comp f = f') :
      Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom f) =
        (Over.mk (Spec.map (CommRingCat.ofHom f'))).hom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hq]
    rfl
  let M (R : Type u) [CommRing R] (q : B →+* R) (f' : A₀ →+* R) (hq : q.comp f = f')
      (χ : MonoidAlgebra A₀ G →+* R) (hχ : χ.comp (algebraMap A₀ (MonoidAlgebra A₀ G)) = f') :
      Matrix (Fin n) (Fin n) R :=
    ρ.mat R f' (m (Over.mk (Spec.map (CommRingCat.ofHom f')))
      (Spec.map (CommRingCat.ofHom q)) (str R q f' hq) (torusPoint f' χ hχ)).val
  have Mmul (R : Type u) [CommRing R] (q : B →+* R) (f' : A₀ →+* R) (hq : q.comp f = f')
      (χ₁ χ₂ χ₃ : MonoidAlgebra A₀ G →+* R) (h₁ h₂ h₃)
      (hc : ∀ g : G, χ₃ (MonoidAlgebra.single g 1) =
        χ₁ (MonoidAlgebra.single g 1) * χ₂ (MonoidAlgebra.single g 1)) :
      M R q f' hq χ₃ h₃ = M R q f' hq χ₁ h₁ * M R q f' hq χ₂ h₂ := by
    have h1 := hmul (Over.mk (Spec.map (CommRingCat.ofHom f'))) (Spec.map (CommRingCat.ofHom q))
      (str R q f' hq) (torusPoint f' χ₁ h₁) (torusPoint f' χ₂ h₂)
    rw [(torusPoint_mul_iff f' χ₁ χ₂ χ₃ h₁ h₂ h₃).mpr hc] at h1
    exact (congrArg (ρ.mat R f') h1).trans (ρ.mul R f' _ _ (vert _) (vert _))
  have Mnat (R : Type u) [CommRing R] (q : B →+* R) (f' : A₀ →+* R) (hq : q.comp f = f')
      (χ : MonoidAlgebra A₀ G →+* R) (hχ) (R' : Type u) [CommRing R'] (k : R →+* R')
      (q' : B →+* R') (hq' : k.comp q = q') (f'' : A₀ →+* R') (hq'' : q'.comp f = f'')
      (χ' : MonoidAlgebra A₀ G →+* R') (hχ') (hk : k.comp χ = χ') :
      M R' q' f'' hq'' χ' hχ' = (M R q f' hq χ hχ).map k := by
    have hk' : k.comp f' = f'' := by rw [← hq, ← RingHom.comp_assoc, hq', hq'']
    have gen : ∀ (v' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of B)) (hv')
        (a' : Over.mk (Spec.map (CommRingCat.ofHom f'')) ⟶ (torusSpec A₀ I).X),
        (affineTestMap f' f'' k hk').left ≫ Spec.map (CommRingCat.ofHom q) = v' →
        affineTestMap f' f'' k hk' ≫ torusPoint f' χ hχ = a' →
        (m (Over.mk (Spec.map (CommRingCat.ofHom f'))) (Spec.map (CommRingCat.ofHom q))
            (str R q f' hq) (torusPoint f' χ hχ)).val ≫ Z.map (affineTestMap f' f'' k hk').op =
          Z.map (affineTestMap f' f'' k hk').op ≫
            (m (Over.mk (Spec.map (CommRingCat.ofHom f''))) v' hv' a').val := by
      rintro _ _ _ rfl rfl
      exact hnat (affineTestMap f' f'' k hk') _ _ _
    refine ρ.nat R f' R' f'' k hk' _ _ (vert _) (vert _) (gen _ _ _ ?_ ?_)
    · rw [affineTestMap_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hq']
    · exact affineTestMap_comp_torusPoint f' f'' k hk' χ hχ χ' hχ' hk
  have Mone (hq) (hχ) : M B (RingHom.id B) f hq (f.comp (MonoidAlgebra.augmentation A₀ G)) hχ =
      1 := by
    have gen : ∀ (v : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B)) (hv)
        (a : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ (torusSpec A₀ I).X), v = 𝟙 _ → a = 1 →
        (m (Over.mk (Spec.map (CommRingCat.ofHom f))) v hv a).val = 𝟙 _ := by
      rintro _ _ _ rfl rfl
      exact hone
    exact (congrArg (ρ.mat B f) (gen _ _ _ (Spec.map_id _) (torusPoint_one f hχ))).trans
      (ρ.one B f)
  let c₀ : B →+* MonoidAlgebra B G := algebraMap B _
  let χ : MonoidAlgebra A₀ G →+* MonoidAlgebra B G := MonoidAlgebra.mapRingHom G f
  let a : MonoidAlgebra B G →+* MonoidAlgebra (MonoidAlgebra B G) G :=
    MonoidAlgebra.singleOneRingHom
  let b : MonoidAlgebra B G →+* MonoidAlgebra (MonoidAlgebra B G) G :=
    MonoidAlgebra.mapRingHom G MonoidAlgebra.singleOneRingHom
  obtain ⟨c, hc⟩ : ∃ c : MonoidAlgebra B G →+* MonoidAlgebra (MonoidAlgebra B G) G,
      ∀ g r, c (MonoidAlgebra.single g r) =
        MonoidAlgebra.single g (MonoidAlgebra.single g r) := exists_productPoint B
  have ha (g : G) (r : B) : a (MonoidAlgebra.single g r) =
      MonoidAlgebra.single 1 (MonoidAlgebra.single g r) := rfl
  have hb (g : G) (r : B) : b (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (MonoidAlgebra.single 1 r) :=
    MonoidAlgebra.mapRingHom_single _ _ _
  have hc₀ (r : B) : c₀ r = MonoidAlgebra.single 1 r := rfl
  have hχ₀ (g : G) (r : A₀) : χ (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) :=
    MonoidAlgebra.mapRingHom_single _ _ _
  have hba : b.comp c₀ = a.comp c₀ := RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hc₀, hb, ha]
  have hca : c.comp c₀ = a.comp c₀ := RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hc₀, hc, ha]
  have hχc : χ.comp (algebraMap A₀ (MonoidAlgebra A₀ G)) = c₀.comp f := h
  have hstr (k : MonoidAlgebra B G →+* MonoidAlgebra (MonoidAlgebra B G) G)
      (hk : k.comp c₀ = a.comp c₀) :
      (k.comp χ).comp (algebraMap A₀ (MonoidAlgebra A₀ G)) = (a.comp c₀).comp f := by
    rw [RingHom.comp_assoc, hχc, ← RingHom.comp_assoc, hk]
  change IsTorusMatrix (M (MonoidAlgebra B G) c₀ (c₀.comp f) rfl χ hχc)
  refine isTorusMatrix_of_mul _ a b c ha hb hc ?_ ?_
  · rw [← Mnat _ c₀ _ rfl χ hχc _ a (a.comp c₀) rfl _ rfl (a.comp χ) (hstr a rfl) rfl,
      ← Mnat _ c₀ _ rfl χ hχc _ b (a.comp c₀) hba _ rfl (b.comp χ) (hstr b hba) rfl,
      ← Mnat _ c₀ _ rfl χ hχc _ c (a.comp c₀) hca _ rfl (c.comp χ) (hstr c hca) rfl]
    refine Mmul _ (a.comp c₀) _ rfl (a.comp χ) (b.comp χ) (c.comp χ) (hstr a rfl) (hstr b hba)
      (hstr c hca) fun g => ?_
    simp only [RingHom.comp_apply]
    rw [hχ₀, ha, hb, hc, map_one, MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.one_def,
      mul_one]
  · have hε : (MonoidAlgebra.augmentation B G).comp c₀ = RingHom.id B := RingHom.ext fun r => by
      rw [RingHom.comp_apply, hc₀, MonoidAlgebra.augmentation_single]; rfl
    have hεχ : (MonoidAlgebra.augmentation B G).comp χ =
        f.comp (MonoidAlgebra.augmentation A₀ G) :=
      RingHom.ext fun r => MonoidAlgebra.augmentation_mapRingHom _ f r
    have hs : (f.comp (MonoidAlgebra.augmentation A₀ G)).comp
        (algebraMap A₀ (MonoidAlgebra A₀ G)) = f := by
      rw [← hεχ, RingHom.comp_assoc, hχc, ← RingHom.comp_assoc, hε]
      rfl
    rw [← Mnat _ c₀ _ rfl χ hχc _ (MonoidAlgebra.augmentation B G) (RingHom.id B) hε f rfl
      (f.comp (MonoidAlgebra.augmentation A₀ G)) hs hεχ]
    exact Mone rfl hs

end HodgeAtoms
