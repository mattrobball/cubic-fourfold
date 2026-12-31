module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj

public section

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

universe u
variable {C K L : Type u} [CommRing C] [AddCommGroup K] [Module C K]
  [AddCommGroup L] [Module C L]
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)
  (H : ℤ → Submodule C L) (E : ℕ → Submodule C L) (hE : Antitone E)
  (β : K →ₗ[C] K →ₗ[C] L) (c : ℤ)
  (hG : ∀ u v x y, x ∈ G u → y ∈ G v → β x y ∈ H (u + v + c))
  (h₁ : ∀ n x y, x ∈ F n → β x y ∈ E n)
  (h₂ : ∀ n x y, y ∈ F n → β x y ∈ E n)

/-- Graded symmetry of a bilinear map is preserved by its filtered completion. -/
theorem bilinearMap_symmetric (s : ℤ → ℤ → ℤ)
    (hs : ∀ u v x y, x ∈ G u → y ∈ G v → β x y = s u v • β y x)
    (u v : ℤ) (x y : completion G F hF)
    (hx : x ∈ piece G F hF u) (hy : y ∈ piece G F hF v) :
    bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ x y =
      s u v • bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ y x := by
  have hxy := bilinearMap_mem_piece G F hF G F hF H E hE β c hG h₁ h₂ u v x y hx hy
  have hyx := bilinearMap_mem_piece G F hF G F hF H E hE β c hG h₁ h₂ v u y x hy hx
  have hp : s u v • bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ y x ∈
      piece H E hE (u + v + c) := by
    rw [add_comm u v]
    exact zsmul_mem hyx _
  apply ext_piece H E hE (u + v + c) hxy hp
  intro n
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective ((F n).comap (G u).subtype)
    (proj G F hF u n x)
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective ((F n).comap (G v).subtype)
    (proj G F hF v n y)
  have hxa : proj G F hF u n x = proj G F hF u n (of G F hF u a) := by
    rw [proj_of]
    simpa only [Submodule.mkQ_apply] using ha.symm
  have hyb : proj G F hF v n y = proj G F hF v n (of G F hF v b) := by
    rw [proj_of]
    simpa only [Submodule.mkQ_apply] using hb.symm
  have hleft : proj H E hE (u + v + c) n
      (bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ x y) =
      proj H E hE (u + v + c) n
      (bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
        (of G F hF u a) (of G F hF v b)) := by
    rw [proj_bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ u v x y hx hy,
      proj_bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ u v _ _
        (of_mem_piece G F hF u a) (of_mem_piece G F hF v b), hxa, hyb]
  have hright : proj H E hE (v + u + c) n
      (bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ y x) =
      proj H E hE (v + u + c) n
      (bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
        (of G F hF v b) (of G F hF u a)) := by
    rw [proj_bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ v u y x hy hx,
      proj_bilinearMap G F hF G F hF H E hE β c hG h₁ h₂ v u _ _
        (of_mem_piece G F hF v b) (of_mem_piece G F hF u a), hxa, hyb]
  have hbase : bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
        (of G F hF u a) (of G F hF v b) =
      s u v • bilinearMap G F hF G F hF H E hE β c hG h₁ h₂
        (of G F hF v b) (of G F hF u a) := by
    have ht : (⟨β a b, hG u v a b a.2 b.2⟩ : H (u + v + c)) =
        s u v • (⟨β b a, by simpa only [add_comm u v] using hG v u b a b.2 a.2⟩ : H (u + v + c)) := by
      apply Subtype.ext
      exact hs u v a b a.2 b.2
    have ht2 := congrArg (of H E hE (u + v + c)) ht
    simp only [map_zsmul] at ht2
    have hoff : ∀ {i j : ℤ} (e : i = j) (p : H i) (q : H j),
        (p : L) = q → of H E hE i p = of H E hE j q := by
      intro i j e p q hp
      subst j
      congr 1
      exact Subtype.ext hp
    have ho := hoff (show v + u + c = u + v + c by rw [add_comm v u])
      (⟨β b a, hG v u b a b.2 a.2⟩ : H (v + u + c))
      (⟨β b a, by simpa only [add_comm u v] using hG v u b a b.2 a.2⟩ : H (u + v + c)) rfl
    rw [bilinearMap_of, bilinearMap_of, ho]
    exact ht2
  rw [map_zsmul, hleft]
  rw [show u + v + c = v + u + c by rw [add_comm u v], hright]
  simpa only [map_zsmul] using congrArg (proj H E hE (v + u + c) n) hbase

end HodgeAtoms.NativeFilteredGradedModuleCompletion
